/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted.Update
public import TauCeti.RepresentationTheory.Tensor.Restricted
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Embedding a local factor in a restricted tensor product

On restricting a tensor product to one factor of the group, varying the corresponding
entry of a pure tensor gives an intertwiner. Over a field it is injective when all
the other entries are nonzero. One can choose these entries even if some of the
reference vectors vanish, provided the product is nontrivial. In particular,
smoothness of a nonzero product implies smoothness of each local factor.

## References

* D. Flath, *Decomposition of representations into tensor products* (1979),
  §2, for restricted tensor products of representations.
-/

public section

noncomputable section

open Filter TauCeti TauCeti.RestrictedTensor

namespace Representation

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  {ρ : ∀ i, Representation R (G i) (W i)} {w : ∀ i, W i}
  (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i)

/-- The local intertwiner obtained by holding all other entries fixed at those of `f`. -/
def restrictedTensorFactor (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) :
    IntertwiningMap (ρ j)
      ((restrictedTensor ρ w hw).comp (RestrictedProduct.mulSingleMonoidHom K j)) :=
  (tprodUpdate R f hf j).intertwiningMap_of_isIntertwiningMap _ _ fun g x ↦ by
    rw [MonoidHom.comp_apply, RestrictedProduct.mulSingleMonoidHom_apply,
      tprodUpdate_apply, tprodUpdate_apply, restrictedTensor_tprod]
    congr 1
    funext i
    obtain rfl | hij := eq_or_ne i j
    · simp
    · rw [Function.update_of_ne hij, Function.update_of_ne hij,
        RestrictedProduct.mulSingle_eq_of_ne _ _ hij, map_one, one_apply_eq_self]

@[simp]
theorem restrictedTensorFactor_toLinearMap (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite)
    (j : ι) :
    (restrictedTensorFactor hw f hf j).toLinearMap = tprodUpdate R f hf j :=
  (rfl)

@[simp]
theorem restrictedTensorFactor_apply (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite)
    (j : ι) (x : W j) :
    restrictedTensorFactor hw f hf j x = tprodUpdate R f hf j x :=
  (rfl)

/-- For projective modules over a commutative semiring with cancellation away from zero,
the local intertwiner embeds the factor if the other entries are nonzero. -/
theorem restrictedTensorFactor_injective [IsCancelMulZero R] [∀ i, Module.Projective R (W i)]
    (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) (hn : ∀ i ≠ j, f i ≠ 0) :
    Function.Injective (restrictedTensorFactor hw f hf j) := by
  rw [← IntertwiningMap.coe_toLinearMap, restrictedTensorFactor_toLinearMap]
  exact tprodUpdate_injective f hf j hn

/-- For projective modules over a commutative semiring with cancellation away from zero,
each factor of a nonzero restricted tensor product embeds in its restriction to the local group.
This allows finitely many zero references. -/
theorem exists_injective_intertwiningMap_restrictedTensor_comp_mulSingle [IsCancelMulZero R]
    [∀ i, Module.Projective R (W i)] [Nontrivial (RestrictedTensor R W w)] (j : ι) :
    ∃ T : IntertwiningMap (ρ j)
      ((restrictedTensor ρ w hw).comp (RestrictedProduct.mulSingleMonoidHom K j)),
      Function.Injective T := by
  obtain ⟨f, hf, hn⟩ := exists_forall_ne_zero R (w := w)
  exact ⟨_, restrictedTensorFactor_injective hw f hf j fun i _ ↦ hn i⟩

variable {hw} in
/-- For projective modules over a commutative semiring with cancellation away from zero,
every factor of a nonzero smooth restricted tensor product is smooth. -/
theorem IsSmooth.of_restrictedTensor [∀ i, TopologicalSpace (G i)] [IsCancelMulZero R]
    [∀ i, Module.Projective R (W i)] [Nontrivial (RestrictedTensor R W w)]
    [IsSmooth (restrictedTensor ρ w hw)] (j : ι) : IsSmooth (ρ j) := by
  obtain ⟨T, hT⟩ := exists_injective_intertwiningMap_restrictedTensor_comp_mulSingle hw j
  have := IsSmooth.comp (ρ := restrictedTensor ρ w hw)
    (φ := RestrictedProduct.mulSingleMonoidHom K j) (continuous_restrictedProduct_mulSingle K j)
  exact IsSmooth.of_injective T hT

end Representation
