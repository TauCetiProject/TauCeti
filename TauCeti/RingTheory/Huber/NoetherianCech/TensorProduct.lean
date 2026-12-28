/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Localization.Finiteness
public import TauCeti.RingTheory.Huber.NoetherianCech.Completion
public import TauCeti.RingTheory.Huber.LocalizationTopology.TensorProduct
import TauCeti.Topology.Algebra.Module.TensorProduct

/-!
# Tensor products in the completed rational Čech complex

For a finite module `M` over a Huber ring `B` with a noetherian ring of definition, the
completed term in degree `p` is the product, over the faces `S` of size `p + 1`, of the
completed rational localizations tensored over `B` with `M`. Each tensor product carries
its natural module topology over the completed localization. This identifies the terms
obtained by completing the algebraic complex with the terms used for analytic sections.
The algebraic localizations need not be separated.

`completedTermTensorHomeomorph` combines `completedTermPiEquiv` with
`PairOfDefinition.ratLocTensorHomeomorph` for the localization maps. It takes the augmentation
to scalar extension and the differential to the alternating sum of restrictions on the ring
factor, leaving the module factor unchanged.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §2, proof of Theorem 2.5, Case I, complexes (*) and (**) on pp. 526–527.
-/

public section

open TensorProduct UniformSpace LocalizedModule

namespace TauCeti.Huber.NoetherianCech

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  {ι : Type*} (f : ι → B) (P : PairOfDefinition B) (M : Type*) [AddCommGroup M] [Module B M]
  (hf : Ideal.span (Set.range f) = ⊤) (p : ℕ) (S : Finset ι)

variable [Finite ι]

/-- The completed rational localization on a face of the standard covering. -/
abbrev faceRatLoc :=
  ratLoc P (finite_numerators f p).toFinset (∏ i ∈ S, f i)
    (hasDenominatorPower_toFinset f P hf p S)

section Restriction

variable [DecidableEq ι] (a : S)

/-- The continuous coefficient homomorphism from the face with vertex `a` deleted to
the full face, obtained by completing the canonical localization homomorphism. -/
noncomputable def faceRatLocRestriction :
    faceRatLoc f P hf p (S.erase a.val) →A[B] faceRatLoc f P hf (p + 1) S :=
  ratLocRestriction P _ _ (hasDenominatorPower_toFinset f P hf p (S.erase a.val))
    _ _ (hasDenominatorPower_toFinset f P hf (p + 1) S) (f a.val)
    (Finset.prod_erase_mul S f a.property).symm <| by
      simp only [Set.Finite.mem_toFinset]
      exact fun _ ht ↦ mul_mem_numerators f ht a.val

/-- The underlying ring map is restriction along the refinement with cofactor `f a.val`. -/
@[simp]
theorem faceRatLocRestriction_toRingHom :
    ((faceRatLocRestriction f P hf p S a).toAlgHom : _ →+* _) =
      P.restrictionRingHom _ _ _ (hasDenominatorPower_toFinset f P hf p (S.erase a.val))
        _ _ _ (hasDenominatorPower_toFinset f P hf (p + 1) S) (f a.val)
        (Finset.prod_erase_mul S f a.property).symm (by
          simp only [Set.Finite.coe_toFinset]
          exact fun _ ht ↦ mul_mem_numerators f ht a.val) := by
  rw [faceRatLocRestriction, ratLocRestriction_toRingHom]

/-- On the dense localization the restriction is the deleted-face homomorphism. -/
@[simp]
theorem faceRatLocRestriction_coe (r : Localization.Away (∏ i ∈ S.erase a.val, f i)) :
    faceRatLocRestriction f P hf p S a r =
      (cechLocalizationEraseRingHom f S a r : faceRatLoc f P hf (p + 1) S) := by
  rw [faceRatLocRestriction, ratLocRestriction_coe, cechLocalizationEraseRingHom_eq_awayLift]

end Restriction

/-- The tensor product of the completed rational localization with the original module. -/
abbrev faceTensor := faceRatLoc f P hf p S ⊗[B] M

/-- The natural module topology on the tensor product over the completed face ring. -/
@[instance_reducible]
noncomputable def faceTensorTopology : TopologicalSpace (faceTensor f P M hf p S) :=
  moduleTopology (faceRatLoc f P hf p S) (faceTensor f P M hf p S)

/-- The face tensor carries the module topology over the completed rational localization. -/
theorem isModuleTopology_faceTensorTopology :
    letI := faceTensorTopology f P M hf p S
    IsModuleTopology (faceRatLoc f P hf p S) (faceTensor f P M hf p S) :=
  inferInstance

/-- The product of the tensors of the completed face rings with `M`, with each factor
carrying its natural topology as a module over the corresponding completed ring. -/
@[instance_reducible]
noncomputable def tensorTermTopology :
    TopologicalSpace (∀ S : {S : Finset ι // S.card = p + 1}, faceTensor f P M hf p S.val) :=
  @Pi.topologicalSpace {S : Finset ι // S.card = p + 1}
    (fun S ↦ faceTensor f P M hf p S.val)
    fun S ↦ faceTensorTopology f P M hf p S.val

/-- The topology on the tensor term is the product of the natural module topologies. -/
theorem tensorTermTopology_eq_pi :
    tensorTermTopology f P M hf p =
      @Pi.topologicalSpace {S : Finset ι // S.card = p + 1}
        (fun S ↦ faceTensor f P M hf p S.val)
        fun S ↦ faceTensorTopology f P M hf p S.val :=
  (rfl)

variable [IsNoetherianRing P.ringOfDefinition]

section Face

variable [Module.Finite (Localization.Away (∏ i ∈ S, f i))
  (LocalizedModule (.powers (∏ i ∈ S, f i)) M)]

/-- The completed localized module is the tensor product with the completed face ring. -/
noncomputable def completedFaceTensorHomeomorph :
    letI := faceTensorTopology f P M hf p S
    completedFace f P M hf p S ≃ₜ+ faceTensor f P M hf p S := by
  letI := faceModuleUniformSpace f P M hf p S
  exact P.ratLocTensorHomeomorph _ _ (hasDenominatorPower_toFinset f P hf p S) M
    (isModuleTopology_faceModuleUniformSpace f P M hf p S)

/-- A fraction `m/s` on the algebraic face maps to `(1/s) ⊗ m`. -/
@[simp]
theorem completedFaceTensorHomeomorph_coe_mk (m : M)
    (s : Submonoid.powers (∏ i ∈ S, f i)) :
    completedFaceTensorHomeomorph f P M hf p S (mk m s : completedFace f P M hf p S) =
      (Localization.mk 1 s : faceRatLoc f P hf p S) ⊗ₜ[B] m := by
  let := faceModuleUniformSpace f P M hf p S
  exact P.ratLocTensorHomeomorph_coe_mk _ _ (hasDenominatorPower_toFinset f P hf p S) M
    (isModuleTopology_faceModuleUniformSpace f P M hf p S) m s

/-- A module element with denominator one extends to the same generator on the face. -/
@[simp high]
theorem completedFaceTensorHomeomorph_coe_mk_one (m : M) :
    completedFaceTensorHomeomorph f P M hf p S
        (mk m (1 : Submonoid.powers (∏ i ∈ S, f i)) : completedFace f P M hf p S) =
      (1 : faceRatLoc f P hf p S) ⊗ₜ[B] m := by
  let := faceModuleUniformSpace f P M hf p S
  exact P.ratLocTensorHomeomorph_coe_mk_one _ _ (hasDenominatorPower_toFinset f P hf p S) M
    (isModuleTopology_faceModuleUniformSpace f P M hf p S) m

/-- On the original localization the comparison respects the base ring action. -/
@[simp]
theorem completedFaceTensorHomeomorph_coe_smul (b : B)
    (x : LocalizedModule (.powers (∏ i ∈ S, f i)) M) :
    completedFaceTensorHomeomorph f P M hf p S (↑(b • x) : completedFace f P M hf p S) =
      b • completedFaceTensorHomeomorph f P M hf p S (x : completedFace f P M hf p S) := by
  let := faceModuleUniformSpace f P M hf p S
  exact P.ratLocTensorHomeomorph_coe_smul _ _ (hasDenominatorPower_toFinset f P hf p S) M
    (isModuleTopology_faceModuleUniformSpace f P M hf p S) b x

/-- Restriction of algebraic sections becomes change of coefficients on tensors.
The formula holds for any algebra homomorphism between the two completed face rings. -/
theorem completedFaceTensorHomeomorph_coe_restriction
    {U : Finset ι} [Module.Finite (Localization.Away (∏ i ∈ U, f i))
      (LocalizedModule (.powers (∏ i ∈ U, f i)) M)]
    (hUS : U ⊆ S) (q : ℕ)
    (ρ : faceRatLoc f P hf p U →ₐ[B] faceRatLoc f P hf q S)
    (x : LocalizedModule (.powers (∏ i ∈ U, f i)) M) :
    completedFaceTensorHomeomorph f P M hf q S
        (↑(cechLocalizationRestriction M f hUS x) :
          completedFace f P M hf q S) =
      ρ.toLinearMap.rTensor M (completedFaceTensorHomeomorph f P M hf p U x) := by
  let := faceModuleUniformSpace f P M hf p U
  let := faceModuleUniformSpace f P M hf q S
  exact P.ratLocTensorHomeomorph_coe_restriction _ _ (hasDenominatorPower_toFinset f P hf p U) M
    (isModuleTopology_faceModuleUniformSpace f P M hf p U)
    _ _ (hasDenominatorPower_toFinset f P hf q S)
    (isModuleTopology_faceModuleUniformSpace f P M hf q S)
    (cechLocalizationRestriction M f hUS) (cechLocalizationRestriction_mk M f hUS) ρ x

end Face

variable [Module.Finite B M]

/-- The completed Čech term as a product of tensor products with completed rational
localizations, as in Huber's complex (*). -/
noncomputable def completedTermTensorHomeomorph :
    letI := tensorTermTopology f P M hf p
    completedTerm f P M hf p ≃ₜ+
      ∀ S : {S : Finset ι // S.card = p + 1}, faceTensor f P M hf p S.val := by
  letI : ∀ S : {S : Finset ι // S.card = p + 1}, TopologicalSpace (faceTensor f P M hf p S.val) :=
    fun S ↦ faceTensorTopology f P M hf p S.val
  let e := fun S : {S : Finset ι // S.card = p + 1} ↦
    completedFaceTensorHomeomorph f P M hf p S.val
  exact (completedTermPiEquiv f P M hf p).trans (ContinuousAddEquiv.mk'
    (Homeomorph.piCongrRight fun S ↦ (e S).toHomeomorph)
    fun x y ↦ funext fun S ↦ map_add (e S) (x S) (y S))

/-- The coordinate on a face is the single-face comparison of that completed coordinate. -/
@[simp]
theorem completedTermTensorHomeomorph_apply (x : completedTerm f P M hf p)
    (S : {S : Finset ι // S.card = p + 1}) :
    completedTermTensorHomeomorph f P M hf p x S =
      completedFaceTensorHomeomorph f P M hf p S.val (completedTermPiEquiv f P M hf p x S) :=
  (rfl)

/-- The augmentation of an original section is its scalar extension on every chart. -/
theorem completedTermTensorHomeomorph_completedAugmentation_coe
    [UniformSpace M] [IsUniformAddGroup M] [IsModuleTopology B M] (m : M) :
    completedTermTensorHomeomorph f P M hf 0 (completedAugmentation f P M hf m) =
      fun S : {S : Finset ι // S.card = 0 + 1} ↦ (1 : faceRatLoc f P hf 0 S.val) ⊗ₜ[B] m := by
  funext S
  simp

/-- The comparison intertwines the completed differential with the alternating sum of
changes of coefficients along the rational localization homomorphisms. -/
theorem completedTermTensorHomeomorph_completedDifferential [LinearOrder ι]
    (x : completedTerm f P M hf p) (S : {S : Finset ι // S.card = p + 1 + 1}) :
    completedTermTensorHomeomorph f P M hf (p + 1) (completedDifferential f P M hf p x) S =
      ∑ a ∈ S.val.attach, ((-1) ^ (S.val.filter (· < a.val)).card : B) •
        (faceRatLocRestriction f P hf p S.val a).toAlgHom.toLinearMap.rTensor M
          (completedTermTensorHomeomorph f P M hf p x
            ⟨S.val.erase a.val, by rw [Finset.card_erase_of_mem a.property, S.property]; rfl⟩) := by
  let := termUniformSpace f P M hf p
  let := faceTensorTopology f P M hf (p + 1) S.val
  let A := faceRatLoc f P hf (p + 1) S.val
  let T := faceTensor f P M hf (p + 1) S.val
  have := IsModuleTopology.isTopologicalAddGroup A T
  have := IsModuleTopology.toContinuousSMul A T
  have : ContinuousSMul B T := IsScalarTower.continuousSMul A
  have : T2Space T := (completedFaceTensorHomeomorph f P M hf (p + 1) S.val).toHomeomorph.t2Space
  simp only [completedTermTensorHomeomorph_apply]
  refine Completion.induction_on x (isClosed_eq ?_ ?_) ?_
  · exact (completedFaceTensorHomeomorph f P M hf (p + 1) S.val).continuous.comp
      (((continuous_apply S).comp (completedTermPiEquiv f P M hf (p + 1)).continuous).comp
        (continuous_completedDifferential f P M hf p))
  · apply continuous_finsetSum
    intro a _
    let := faceTensorTopology f P M hf p (S.val.erase a.val)
    let ρ := faceRatLocRestriction f P hf p S.val a
    let U : {U : Finset ι // U.card = p + 1} :=
      ⟨S.val.erase a.val, by rw [Finset.card_erase_of_mem a.property, S.property]; rfl⟩
    have hproj := (continuous_apply U).comp (completedTermPiEquiv f P M hf p).continuous
    have hcoe := (completedFaceTensorHomeomorph f P M hf p U.val).continuous.comp hproj
    exact ((ρ.toAlgHom.continuous_rTensor (M := M) ρ.continuous).comp hcoe).const_smul
      (((-1) ^ (S.val.filter (· < a.val)).card) : B)
  · intro y
    let := faceModuleUniformSpace f P M hf (p + 1) S.val
    simp only [completedDifferential_coe, completedTermPiEquiv_coe,
      cechLocalizationDifferential_apply]
    rw [← Completion.toCompl_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Completion.toCompl_apply, completedFaceTensorHomeomorph_coe_smul,
      completedFaceTensorHomeomorph_coe_restriction f P M hf p S.val
        (S.val.erase_subset a.val) (p + 1)
        (faceRatLocRestriction f P hf p S.val a).toAlgHom]

end TauCeti.Huber.NoetherianCech
