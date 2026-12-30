/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.RestrictedProduct
public import TauCeti.RepresentationTheory.Smooth.Hecke.Module
public import TauCeti.RepresentationTheory.Tensor.Restricted
public import TauCeti.RingTheory.PiTensorProduct.Restricted.Module
import TauCeti.Topology.Algebra.RestrictedProduct.Finprod

/-!
# The Hecke algebra of a restricted product acting on a restricted tensor product

Let `U i` be compact open subgroups of Hausdorff topological groups `G i`, and let `ρ i` be smooth
representations of the `G i` on modules `W i` over a commutative semiring `A`, with reference
vectors `w i`, almost all of them fixed by `U i`. The restricted product `Πʳ i, [G i, U i]` acts on
the restricted tensor product of the `W i` (`Representation.restrictedTensor`), and this
representation is smooth, so the Hecke algebra of the restricted product acts on it. Under the
isomorphism `TauCeti.HeckeAlgebra.restrictedTensorEquiv` of this Hecke algebra with the restricted
tensor product of the Hecke algebras of the `G i`, the action is factorwise:

`(⨂ₜ i, f i) · (⨂ₜ i, v i) = ⨂ₜ i, f i · v i`.

This holds for every choice of Haar measures giving the `U i` and `∏ i, U i` invertible volumes: the
volumes in the integral over the restricted product cancel those in the isomorphism. The integral is
computed by `TauCeti.HaarMeasureWithValues.integral_eq_smul_multilinearMap`, since the integrand is
a multilinear expression in the integrands of finitely many factors.

If all the `w i` are fixed by `U i`, the reference vectors are fixed by the idempotents `e_{U i}`,
the restricted tensor product of the Hecke algebras acts by
`TauCeti.RestrictedTensorAlgebra.action`, and the two actions agree. When finitely many of the `w i`
are not fixed, `RestrictedTensorAlgebra.action` does not apply, but the formula on pure tensors
still holds.

## Main results

* `TauCeti.HaarMeasureWithValues.integratedActionHom_restrictedTensorEquiv_tprod`: restricted pure
  tensors act factorwise.
* `TauCeti.HaarMeasureWithValues.integratedActionHom_restrictedTensorEquiv`: the comparison with the
  action of the restricted tensor product algebra.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2.
-/

public section

open Filter Function LocallyConstant TauCeti Representation
open scoped RestrictedProduct

namespace TauCeti.HaarMeasureWithValues

variable {ι : Type*} [DecidableEq ι] {A : Type*} [CommSemiring A] {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, IsTopologicalGroup (G i)] {U : ∀ i, OpenSubgroup (G i)}
  {hU : ∀ i, IsCompact (U i : Set (G i))} {ν : ∀ i, HaarMeasureWithValues A (G i)}
  {μ : HaarMeasureWithValues A (Πʳ i, [G i, U i])}
  (hν : ∀ i, IsUnit (ν i ((U i).toCompactOpens (hU i))))
  (hμ : IsUnit (μ ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU))))
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module A (W i)]
  {ρ : ∀ i, Representation A (G i) (W i)} [∀ i, (ρ i).IsSmooth] {w : ∀ i, W i}

/-- The restricted tensor product of smooth representations is smooth for the restricted product
with respect to open subgroups `U i`. -/
instance isSmooth_restrictedTensor_openSubgroup
    (hw : ∀ᶠ i in cofinite, ∀ g ∈ U i, ρ i g (w i) = w i) :
    IsSmooth (restrictedTensor ρ w hw) :=
  isSmooth_restrictedTensor hw fun i ↦ (U i).isOpen

omit [DecidableEq ι] in
/-- If almost all `f i` are the idempotents `e_{U i}` and almost all `v i` are the references `w i`,
then almost all `f i · v i` are the references. -/
theorem finite_setOf_integratedActionHom_ne (hw : ∀ᶠ i in cofinite, ∀ g ∈ U i, ρ i g (w i) = w i)
    {f : ∀ i, HeckeAlgebra (ν i)}
    (hf : {i | f i ≠ HeckeAlgebra.normalizedIndicator (ν i) (U i) (hU i) (hν i)}.Finite)
    {v : ∀ i, W i} (hv : {i | v i ≠ w i}.Finite) :
    {i | integratedActionHom (ν i) (ρ i) (f i) (v i) ≠ w i}.Finite :=
  eventually_cofinite.1 <| (hw.and ((eventually_cofinite.2 hf).and (eventually_cofinite.2 hv))).mono
    fun i ⟨h₁, h₂, h₃⟩ ↦ by
      rw [h₂, h₃, integratedActionHom_apply,
        integratedAction_normalizedIndicator_eq_self_of_forall _ _ _ h₁]

/-- **Restricted pure tensors in the Hecke algebra act factorwise**:
`(⨂ₜ i, f i) · (⨂ₜ i, v i) = ⨂ₜ i, f i · v i` on the restricted tensor product of smooth
representations `ρ i`, for reference vectors `w i` almost all of which are fixed by `U i`. -/
theorem integratedActionHom_restrictedTensorEquiv_tprod
    (hw : ∀ᶠ i in cofinite, ∀ g ∈ U i, ρ i g (w i) = w i)
    (f : ∀ i, HeckeAlgebra (ν i))
    (hf : {i | f i ≠ HeckeAlgebra.normalizedIndicator (ν i) (U i) (hU i) (hν i)}.Finite)
    (v : ∀ i, W i) (hv : {i | v i ≠ w i}.Finite) :
    integratedActionHom μ (restrictedTensor ρ w hw)
        (HeckeAlgebra.restrictedTensorEquiv hν hμ (RestrictedTensorAlgebra.tprod A _ f hf))
        (RestrictedTensor.tprod A w v hv) =
      RestrictedTensor.tprod A w (fun i ↦ integratedActionHom (ν i) (ρ i) (f i) (v i))
        (finite_setOf_integratedActionHom_ne hν hw hf hv) := by
  -- Outside the finite set `S` everything is the reference.
  have hS := eventually_cofinite.1 (hw.and ((eventually_cofinite.2 hf).and
    (eventually_cofinite.2 hv)))
  have hS' {i} (hi : i ∉ hS.toFinset) : (∀ g ∈ U i, ρ i g (w i) = w i) ∧
      f i = HeckeAlgebra.normalizedIndicator (ν i) (U i) (hU i) (hν i) ∧ v i = w i := by
    simpa using hi
  set S := hS.toFinset
  have hfi {i} (hi : i ∉ S) (g : G i) : ν i ((U i).toCompactOpens (hU i)) *
      (f i).toCompactlySupported.val g = (U i : Set (G i)).indicator 1 g := by
    rw [(hS' hi).2.1, HeckeAlgebra.normalizedIndicator_apply]
    by_cases hg : g ∈ (U i : Set (G i)) <;> simp [hg]
  rw [integratedActionHom_apply, integratedAction_apply,
    integral_eq_smul_multilinearMap hU μ hν (S := S)
      ((↑hμ.unit⁻¹ : A) • (RestrictedTensor.ofFinite A W w S).compMultilinearMap
        (PiTensorProduct.tprod A))
      (fun i ↦ ν i ((U i).toCompactOpens (hU i)) •
        (ρ i).orbitIntegrand (f i).toCompactlySupported (v i)) _ (fun x hx ↦ ?_)
      fun x ⟨i, hi, hxi⟩ ↦ ?_]
  · -- The volumes cancel.
    have h (i : ι) (m : W i) :
        (↑(hν i).unit⁻¹ : A) • ν i ((U i).toCompactOpens (hU i)) • m = m := by
      rw [smul_smul, (hν i).val_inv_mul, one_smul]
    simp only [map_smul, h, smul_apply, LinearMap.compMultilinearMap_apply,
      smul_smul, hμ.mul_val_inv, one_smul]
    rw [RestrictedTensor.tprod_eq_ofFinite _ _ S fun i hi ↦ ?_]
    · simp only [integratedActionHom_apply, integratedAction_apply]
    · rw [(hS' hi).2.1, (hS' hi).2.2, integratedActionHom_apply,
        integratedAction_normalizedIndicator_eq_self_of_forall _ _ _ (hS' hi).1]
  · -- At a point `x` with `x i ∈ U i` for `i ∉ S`, only the coordinates in `S` contribute.
    rw [orbitIntegrand_apply, HeckeAlgebra.restrictedTensorEquiv_tprod_apply,
      restrictedTensor_tprod, RestrictedTensor.tprod_eq_ofFinite _ _ S fun i hi ↦ by
        rw [(hS' hi).2.2, (hS' hi).1 _ (hx i hi)],
      finprod_eq_prod_of_mulSupport_subset (s := S) _ (mulSupport_subset_iff'.2 fun i hi ↦ ?_),
      ← Finset.prod_coe_sort]
    · simp only [Submodule.coe_smul, orbitIntegrand_apply,
        smul_apply, LinearMap.compMultilinearMap_apply, smul_smul]
      rw [MultilinearMap.map_smul_univ, map_smul, smul_smul]
      simp
    · rw [hfi (by simpa using hi)]
      exact Set.indicator_of_mem (hx i (by simpa using hi)) 1
  · -- At the other points the test function vanishes.
    rw [orbitIntegrand_apply, HeckeAlgebra.restrictedTensorEquiv_tprod_apply,
      finprod_eq_zero _ i ?_ ?_, mul_zero, zero_smul]
    · rw [hfi hi]
      exact Set.indicator_of_notMem hxi 1
    · exact RestrictedProduct.hasFiniteMulSupport_apply_of_eventually_eq_indicator
        (f := fun i g ↦ ν i ((U i).toCompactOpens (hU i)) * (f i).toCompactlySupported.val g)
        (eventually_cofinite.2 (S.finite_toSet.subset fun i hi ↦ by_contra fun h ↦
          hi (funext fun g ↦ hfi h g))) x

/-- **The Hecke algebra of a restricted product acts through the restricted tensor product of the
local actions.** If every reference `w i` is fixed by `U i`, then the isomorphism
`HeckeAlgebra.restrictedTensorEquiv` identifies the integrated action on the restricted tensor
product of the `ρ i` with the action of the restricted tensor product algebra. -/
theorem integratedActionHom_restrictedTensorEquiv (hw : ∀ i, ∀ g ∈ U i, ρ i g (w i) = w i)
    (t : RestrictedTensorAlgebra A (fun i ↦ HeckeAlgebra (ν i))
      (fun i ↦ HeckeAlgebra.normalizedIndicator (ν i) (U i) (hU i) (hν i))
      (fun i ↦ HeckeAlgebra.isIdempotentElem_normalizedIndicator (hν i))) :
    integratedActionHom μ (restrictedTensor ρ w (.of_forall hw))
        (HeckeAlgebra.restrictedTensorEquiv hν hμ t) =
      RestrictedTensorAlgebra.action (fun i ↦ integratedActionHom (ν i) (ρ i)) w _
        (fun i ↦ by rw [integratedActionHom_apply,
          integratedAction_normalizedIndicator_eq_self_of_forall _ _ (hν i) (hw i)]) t := by
  have h : (integratedActionHom μ (restrictedTensor ρ w (.of_forall hw)) :
        HeckeAlgebra μ →ₗ[A] Module.End A (RestrictedTensor A W w)) ∘ₗ
      (HeckeAlgebra.restrictedTensorEquiv hν hμ).toLinearEquiv.toLinearMap =
      (RestrictedTensorAlgebra.action (fun i ↦ integratedActionHom (ν i) (ρ i)) w
        (fun i ↦ HeckeAlgebra.isIdempotentElem_normalizedIndicator (hν i))
        (fun i ↦ by rw [integratedActionHom_apply,
          integratedAction_normalizedIndicator_eq_self_of_forall _ _ (hν i) (hw i)]) :
      RestrictedTensorAlgebra A _ _ _ →ₗ[A] Module.End A (RestrictedTensor A W w)) := by
    refine RestrictedTensorAlgebra.linearMap_ext_tprod fun f hf ↦
      RestrictedTensor.hom_ext_tprod fun v hv ↦ ?_
    simpa using integratedActionHom_restrictedTensorEquiv_tprod hν hμ (.of_forall hw) f hf v hv
  exact LinearMap.congr_fun h t

end TauCeti.HaarMeasureWithValues
