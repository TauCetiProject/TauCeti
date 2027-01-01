/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Pi.External
public import TauCeti.RepresentationTheory.Whittaker.Model
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# Equivariant functionals on external tensor products

Let `ρ i` be representations of monoids `G i`, for `i` in a finite set, and let `χ i` be linear
characters of the `G i`. Functionals `ℓ i` on the `ρ i` which transform by `χ i` have a product
(`Representation.piExternalTensorFunctional`), a functional on the external tensor product which
transforms by the character `g ↦ ∏ i, χ i (g i)` of `∏ i, G i`.

Over coefficients without zero divisors, the external tensor product has a nonzero functional
transforming by this character exactly when each `ρ i` has a nonzero functional transforming by
`χ i`. In one direction take the product. In the other, restrict a functional to the pure tensors
with fixed entries in all slots but one.

For the unipotent radicals of Borel subgroups of quasi-split groups and generic characters `χ i`,
these are Whittaker functionals, and the result says that an external tensor product is generic for
the product of the Whittaker data exactly when each factor is generic. For products of general
linear groups this is
`Representation.nontrivial_intertwiningMap_piExternalTensor_iff_isWhittakerGeneric`. All factors
have to be generic: a trivial representation of `GL₂`, which is not generic for a nontrivial
character (`Representation.not_isWhittakerGeneric_of_forall_apply_eq_self`), spoils the genericity
of its external tensor product with any representation.

## Main definitions

* `Representation.piExternalTensorFunctional`: the product of equivariant functionals.

## Main results

* `Representation.nontrivial_intertwiningMap_piExternalTensor_ofLinearCharacter_iff`: nonzero
  equivariant functionals exist on an external tensor product exactly when they exist on the
  factors.
* `Representation.nontrivial_intertwiningMap_piExternalTensor_iff_isWhittakerGeneric`: genericity
  for a finite product of general linear groups, possibly of different ranks and over different
  rings.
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
family of representations `ρ i` has a nonzero functional transforming by `g ↦ ∏ i, χ i (g i)`
exactly when each `ρ i` has a nonzero functional transforming by `χ i`. -/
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

end Monoid

open TauCeti Matrix TauCeti.UpperUnitriangularGroup in
/-- **Genericity for a finite product of general linear groups**: the external tensor product of
representations `ρ i` of `GL_{n i + 1}(R i)` has a nonzero Whittaker functional, for the product of
the characters of the unitriangular groups given by the `ψ i`, exactly when each `ρ i` is generic
for `ψ i`. -/
theorem nontrivial_intertwiningMap_piExternalTensor_iff_isWhittakerGeneric [Fintype ι]
    {k : Type*} [CommRing k] [IsDomain k] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] {n : ι → ℕ} {R : ι → Type*} [∀ i, CommRing (R i)]
    (ρ : ∀ i, Representation k (GL (Fin (n i + 1)) (R i)) (V i)) (ψ : ∀ i, AddChar (R i) kˣ) :
    Nontrivial (IntertwiningMap
      ((piExternalTensor ρ).comp (MonoidHom.piMap fun i ↦
        (upperUnitriangularGroup (Fin (n i + 1)) (R i)).subtype))
      (ofLinearCharacter (∏ i, (adjacentChar (ψ i) 1).comp (Pi.evalMonoidHom _ i)))) ↔
      ∀ i, (ρ i).IsWhittakerGeneric (ψ i) := by
  simp only [piExternalTensor_comp_piMap, isWhittakerGeneric_iff_ne_bot,
    nontrivial_intertwiningMap_piExternalTensor_ofLinearCharacter_iff,
    ← Submodule.nontrivial_iff_ne_bot,
    (whittakerFunctionalsIntertwiningMapEquiv _ _).toEquiv.nontrivial_congr]

end Representation
