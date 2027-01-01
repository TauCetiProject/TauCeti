/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Tensor.Pi.External
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# Equivariant functionals on external tensor products

Let `ρ i` be representations of monoids `G i`, for `i` in a finite set, and let `χ i` be linear
characters of the `G i`. Functionals `ℓ i` on the `ρ i` which transform by `χ i` have a product
(`Representation.piExternalTensorFunctional`), a functional on the external tensor product which
transforms by the character `g ↦ ∏ i, χ i (g i)` of `∏ i, G i`.

Over a nontrivial commutative semiring without zero divisors, the external tensor product has a
nonzero functional transforming by this character exactly when each `ρ i` has a nonzero functional
transforming by `χ i`. In one direction take the product. In the other, restrict a functional to the
pure tensors with fixed entries in all slots but one.

For the unipotent radicals of Borel subgroups of quasi-split groups and generic characters `χ i`,
these are Whittaker functionals, and the result says that an external tensor product is generic for
the product of the Whittaker data exactly when each factor is generic.

## Main definitions

* `Representation.piExternalTensorFunctional`: the product of equivariant functionals.

## Main results

* `Representation.nontrivial_intertwiningMap_piExternalTensor_ofLinearCharacter_iff`: over such
  coefficients, nonzero equivariant functionals exist on an external tensor product exactly when
  they exist on the factors.
* `Representation.Equiv.nontrivial_intertwiningMap_comp_piMap_iff`: the same for a representation
  which is equivalent to an external tensor product, and for monoids `N i` acting through
  homomorphisms `N i →* G i`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace Representation

variable {ι : Type*}

section Monoid

variable {k : Type*} [CommSemiring k] {G V : ι → Type*} [∀ i, Monoid (G i)]
  [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] {ρ : ∀ i, Representation k (G i) (V i)}
  {χ : ∀ i, G i →* kˣ}

/-- **The product of equivariant functionals**: if the functionals `ℓ i` transform by the characters
`χ i`, then `⨂ₜ i, v i ↦ ∏ i, ℓ i (v i)` transforms by the character `g ↦ ∏ i, χ i (g i)` of
`∏ i, G i`. -/
def piExternalTensorFunctional [Fintype ι]
    (ℓ : ∀ i, IntertwiningMap (ρ i) (ofLinearCharacter (χ i))) :
    IntertwiningMap (piExternalTensor ρ)
      (ofLinearCharacter (∏ i, (χ i).comp (Pi.evalMonoidHom G i))) :=
  (PiTensorProduct.dualDistrib
    (PiTensorProduct.tprod k fun i ↦ (ℓ i).toLinearMap)).intertwiningMap_of_isIntertwiningMap _ _
      fun g x ↦ by
    induction x using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul_tprod c v =>
      simp [(ℓ _).isIntertwining, Finset.prod_mul_distrib, mul_left_comm]

/-- The product functional multiplies the values of its factors on pure tensors. -/
@[simp]
theorem piExternalTensorFunctional_tprod [Fintype ι]
    (ℓ : ∀ i, IntertwiningMap (ρ i) (ofLinearCharacter (χ i))) (v : ∀ i, V i) :
    piExternalTensorFunctional ℓ (PiTensorProduct.tprod k v) = ∏ i, ℓ i (v i) :=
  PiTensorProduct.dualDistrib_apply _ _

/-- **Equivariant functionals on external tensor products.** The external tensor product of a finite
family of representations `ρ i` over a nontrivial commutative semiring without zero divisors has a
nonzero functional transforming by `g ↦ ∏ i, χ i (g i)` exactly when each `ρ i` has a nonzero
functional transforming by `χ i`. -/
@[simp]
theorem nontrivial_intertwiningMap_piExternalTensor_ofLinearCharacter_iff [Fintype ι]
    [NoZeroDivisors k] [Nontrivial k] :
    Nontrivial (IntertwiningMap (piExternalTensor ρ)
      (ofLinearCharacter (∏ i, (χ i).comp (Pi.evalMonoidHom G i)))) ↔
      ∀ i, Nontrivial (IntertwiningMap (ρ i) (ofLinearCharacter (χ i))) := by
  classical
  simp only [nontrivial_iff_exists_ne (0 : IntertwiningMap _ _)]
  refine ⟨fun ⟨ℓ, hℓ⟩ j ↦ ?_, fun h ↦ ?_⟩
  · -- Restrict `ℓ` to the slot `j` of a pure tensor at which it does not vanish.
    obtain ⟨v, hv⟩ : ∃ v, ℓ (PiTensorProduct.tprod k v) ≠ 0 := by
      by_contra! h
      refine hℓ (IntertwiningMap.ext ?_)
      ext v
      simpa using h v
    have hχ (g : G j) : ∏ i, χ i (Pi.mulSingle j g i) = χ j g := by
      rw [Finset.prod_eq_single j (fun i _ hi ↦ by rw [Pi.mulSingle_eq_of_ne hi, map_one])
        (by simp), Pi.mulSingle_eq_same]
    refine ⟨(ℓ.toLinearMap ∘ₗ (piExternalTensorSlot ρ v j).toLinearMap
      ).intertwiningMap_of_isIntertwiningMap _ _ fun g w ↦ ?_, DFunLike.ne_iff.2 ⟨v j, ?_⟩⟩
    · refine (congrArg ℓ ((piExternalTensorSlot ρ v j).isIntertwining _ _ g w)).trans
        ((ℓ.isIntertwining _ _ (Pi.mulSingle j g) _).trans ?_)
      simp [hχ]
    · simpa using hv
  · choose ℓ hℓ using h
    choose v hv using fun i ↦ DFunLike.ne_iff.1 (hℓ i)
    refine ⟨piExternalTensorFunctional ℓ, DFunLike.ne_iff.2 ⟨PiTensorProduct.tprod k v, ?_⟩⟩
    simpa [Finset.prod_eq_zero_iff] using hv

/-- **Genericity is tested on the tensor factors.** Let `τ` be equivalent to the external tensor
product of a finite family of representations `ρ i` of `G i` over a nontrivial commutative semiring
without zero divisors, and let `χ i` be characters of monoids `N i` which act through homomorphisms
`φ i : N i →* G i`. Then `τ` has a nonzero functional transforming under `∏ i, N i` by the product
of the `χ i` exactly when each `ρ i` has a nonzero functional transforming under `N i` by `χ i`. If
the `(N i, χ i)` are Whittaker data, this says that `τ` is generic exactly when each `ρ i` is. -/
theorem Equiv.nontrivial_intertwiningMap_comp_piMap_iff [Fintype ι] [NoZeroDivisors k]
    [Nontrivial k] {W : Type*} [AddCommMonoid W] [Module k W] {τ : Representation k (∀ i, G i) W}
    (e : τ.Equiv (Representation.piExternalTensor ρ)) {N : ι → Type*} [∀ i, Monoid (N i)]
    (φ : ∀ i, N i →* G i) (χ : ∀ i, N i →* kˣ) :
    Nontrivial (IntertwiningMap (τ.comp (MonoidHom.piMap φ))
      (ofLinearCharacter (∏ i, (χ i).comp (Pi.evalMonoidHom N i)))) ↔
      ∀ i, Nontrivial (IntertwiningMap ((ρ i).comp (φ i)) (ofLinearCharacter (χ i))) := by
  rw [(Equiv.intertwiningMapCongr (e.res (MonoidHom.piMap φ))
    (.refl _)).toEquiv.nontrivial_congr, piExternalTensor_comp_piMap,
    nontrivial_intertwiningMap_piExternalTensor_ofLinearCharacter_iff]

end Monoid

end Representation
