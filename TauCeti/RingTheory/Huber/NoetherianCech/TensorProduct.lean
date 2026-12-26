/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Huber.NoetherianCech.Completion
public import TauCeti.RingTheory.Huber.ModuleTopology.BaseChange
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
import TauCeti.RingTheory.Huber.LocalizationTopology.Noetherian
import TauCeti.Topology.UniformSpace.AbstractCompletion
import TauCeti.Topology.Algebra.Module.TensorProduct
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness

/-!
# Tensor products in the completed rational Čech complex

For a finite module `M` over a Huber ring `B` with a noetherian ring of definition, the
completed term in degree `p` is the product, over the faces `S` of size `p + 1`, of the
completed rational localizations tensored over `B` with `M`. Each tensor product carries
its natural module topology over the completed localization. This identifies the terms
obtained by completing the algebraic complex with the terms used for analytic sections.
The algebraic localizations need not be separated.

`completedTermTensorHomeomorph` combines `UniformSpace.Completion.piEquiv` with
`PairOfDefinition.completedBaseChange` for the localization maps. It takes the augmentation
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

/-- The additive uniformity of the localized module on a face. -/
@[instance_reducible]
noncomputable def faceModuleUniformSpace :
    UniformSpace (LocalizedModule (.powers (∏ i ∈ S, f i)) M) :=
  @IsTopologicalAddGroup.rightUniformSpace _ _ (faceModuleTopology f P M hf p S)
    (isTopologicalAddGroup_faceModuleTopology f P M hf p S)

/-- The face uniformity induces the natural module topology. -/
@[simp]
theorem faceModuleUniformSpace_toTopologicalSpace :
    (faceModuleUniformSpace f P M hf p S).toTopologicalSpace = faceModuleTopology f P M hf p S :=
  (rfl)

/-- The localized module is a uniform additive group for its face uniformity. -/
instance isUniformAddGroup_faceModuleUniformSpace :
    @IsUniformAddGroup _ (faceModuleUniformSpace f P M hf p S) _ :=
  @isUniformAddGroup_of_addCommGroup _ _ (faceModuleTopology f P M hf p S)
    (isTopologicalAddGroup_faceModuleTopology f P M hf p S)

/-- The completion of the module on a single face. -/
abbrev completedFace :=
  @Completion (LocalizedModule (.powers (∏ i ∈ S, f i)) M) (faceModuleUniformSpace f P M hf p S)

/-- The additive uniformity of a Čech term is the product of the face uniformities. -/
theorem termUniformSpace_eq_pi :
    termUniformSpace f P M hf p =
      @Pi.uniformSpace {S : Finset ι // S.card = p + 1}
        (fun S ↦ LocalizedModule (.powers (∏ i ∈ S.val, f i)) M)
        fun S ↦ faceModuleUniformSpace f P M hf p S.val := by
  let G := fun S : {S : Finset ι // S.card = p + 1} ↦
    LocalizedModule (.powers (∏ i ∈ S.val, f i)) M
  let _ : ∀ S, UniformSpace (G S) := fun S ↦ faceModuleUniformSpace f P M hf p S.val
  have : ∀ S, IsUniformAddGroup (G S) := fun S ↦
    isUniformAddGroup_faceModuleUniformSpace f P M hf p S.val
  refine IsUniformAddGroup.ext (isUniformAddGroup_termUniformSpace f P M hf p)
    (inferInstanceAs (IsUniformAddGroup (∀ S, G S))) ?_
  rw [termUniformSpace_toTopologicalSpace, termTopology_eq_pi]

private theorem exists_completedTermHomeomorph :
    ∃ e : completedTerm f P M hf p ≃ₜ
        ∀ S : {S : Finset ι // S.card = p + 1}, completedFace f P M hf p S.val,
      ∀ (x : cechLocalizationTerm M f p) S,
        e (x : completedTerm f P M hf p) S = (x S : completedFace f P M hf p S.val) := by
  let G := fun S : {S : Finset ι // S.card = p + 1} ↦
    LocalizedModule (.powers (∏ i ∈ S.val, f i)) M
  let _ : ∀ S, UniformSpace (G S) := fun S ↦ faceModuleUniformSpace f P M hf p S.val
  unfold completedTerm
  rw [termUniformSpace_eq_pi]
  exact ⟨(Completion.piEquiv G).toHomeomorph,
    fun x S ↦ congrFun (Completion.piEquiv_coe (α := G) x) S⟩

/-- Completing the Čech term amounts to completing the modules on its faces separately. -/
noncomputable def completedTermPi :
    completedTerm f P M hf p ≃ₜ+
      ∀ S : {S : Finset ι // S.card = p + 1}, completedFace f P M hf p S.val := by
  let e := (exists_completedTermHomeomorph f P M hf p).choose
  have he := (exists_completedTermHomeomorph f P M hf p).choose_spec
  let := termUniformSpace f P M hf p
  refine ContinuousAddEquiv.mk' e fun x y ↦ Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_eq (e.continuous.comp (continuous_fst.add continuous_snd))
      ((e.continuous.comp continuous_fst).add (e.continuous.comp continuous_snd))
  · intro x y
    funext S
    simp only [e, ← Completion.coe_add, he, Pi.add_apply]

/-- The comparison on an algebraic cochain is coordinatewise completion. -/
@[simp]
theorem completedTermPi_coe (x : cechLocalizationTerm M f p)
    (S : {S : Finset ι // S.card = p + 1}) :
    completedTermPi f P M hf p (x : completedTerm f P M hf p) S =
      (x S : completedFace f P M hf p S.val) :=
  (exists_completedTermHomeomorph f P M hf p).choose_spec x S

variable [Finite ι]

omit [TopologicalSpace B] [IsTopologicalRing B] in
/-- A finite cover gives a finite numerator set in each degree. -/
theorem finite_numerators : (numerators f p).Finite :=
  (Set.finite_range fun j : Fin (p + 1) → ι ↦ ∏ k, f (j k)).subset fun _ h ↦
    (mem_numerators f).mp h

include hf in
/-- The denominator condition for the finite presentation of a face. -/
theorem hasDenominatorPower_toFinset :
    P.HasDenominatorPower (finite_numerators f p).toFinset (∏ i ∈ S, f i)
      (Localization.Away (∏ i ∈ S, f i)) := by
  rw [Set.Finite.coe_toFinset]
  exact hasDenominatorPower f P hf p S

/-- The completed rational localization on a face of the standard covering. -/
abbrev faceRatLoc :=
  ratLoc P (finite_numerators f p).toFinset (∏ i ∈ S, f i)
    (hasDenominatorPower_toFinset f P hf p S)

section Restriction

variable [DecidableEq ι] (a : S)

/-- The continuous coefficient homomorphism from the face with vertex `a` deleted to
the full face, obtained by completing the canonical localization homomorphism. -/
noncomputable def faceRatLocRestriction :
    faceRatLoc f P hf p (S.erase a.val) →A[B] faceRatLoc f P hf (p + 1) S := by
  let d := hasDenominatorPower_toFinset f P hf p (S.erase a.val)
  let d' := hasDenominatorPower_toFinset f P hf (p + 1) S
  letI := P.locUniformSpace _ _ _ d
  letI := P.locUniformSpace _ _ _ d'
  have := P.isUniformAddGroup_locUniformSpace _ _ _ d
  have := P.isUniformAddGroup_locUniformSpace _ _ _ d'
  have := P.isTopologicalRing_locUniformSpace _ _ _ d
  have := P.isTopologicalRing_locUniformSpace _ _ _ d'
  have hc : Continuous (cechLocalizationEraseRingHom f S a) := by
    rw [P.locUniformSpace_toTopologicalSpace, P.locUniformSpace_toTopologicalSpace,
      cechLocalizationEraseRingHom_eq_awayLift]
    apply P.continuous_awayLift_locTopology _ _ _ d _ _ _ d' (f a.val)
      (Finset.prod_erase_mul S f a.property).symm
    simp only [Set.Finite.coe_toFinset]
    exact fun _ ht ↦ mul_mem_numerators f ht a.val
  have hcont : Continuous (Completion.mapRingHom _ hc) := by
    rw [Completion.coe_mapRingHom]
    exact Completion.continuous_map
  refine { toRingHom := Completion.mapRingHom _ hc
           commutes' := ?_
           cont := hcont }
  intro b
  simp only [algebraMap_ratLoc, PairOfDefinition.toCompletionLoc_apply]
  refine (Completion.mapRingHom_coe hc _).trans ?_
  rw [cechLocalizationEraseRingHom_eq_awayLift, IsLocalization.Away.lift_eq]

/-- On the dense localization the restriction is the deleted-face homomorphism. -/
@[simp]
theorem faceRatLocRestriction_coe (r : Localization.Away (∏ i ∈ S.erase a.val, f i)) :
    faceRatLocRestriction f P hf p S a r =
      (cechLocalizationEraseRingHom f S a r : faceRatLoc f P hf (p + 1) S) := by
  simp only [faceRatLocRestriction, ContinuousAlgHom.coe_mk', AlgHom.coe_mk,
    Completion.mapRingHom_coe]

end Restriction

/-- The tensor product of the completed rational localization with the original module. -/
abbrev faceTensor := faceRatLoc f P hf p S ⊗[B] M

/-- The natural module topology on the tensor product over the completed face ring. -/
@[instance_reducible]
noncomputable def faceTensorTopology : TopologicalSpace (faceTensor f P M hf p S) :=
  moduleTopology (faceRatLoc f P hf p S) (faceTensor f P M hf p S)

/-- The tensor factor carries the module topology over the completed face ring. -/
instance isModuleTopology_faceTensorTopology :
    letI := faceTensorTopology f P M hf p S
    IsModuleTopology (faceRatLoc f P hf p S) (faceTensor f P M hf p S) :=
  letI := moduleTopology (faceRatLoc f P hf p S) (faceTensor f P M hf p S)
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

variable [Module.Finite B M] [IsNoetherianRing P.ringOfDefinition]

/-- The completed localized module is the tensor product with the completed face ring. -/
noncomputable def completedFaceTensorHomeomorph :
    letI := faceTensorTopology f P M hf p S
    completedFace f P M hf p S ≃ₜ+ faceTensor f P M hf p S := by
  let A := Localization.Away (∏ i ∈ S, f i)
  let N := LocalizedModule (.powers (∏ i ∈ S, f i)) M
  let d := hasDenominatorPower_toFinset f P hf p S
  letI := P.locUniformSpace _ _ _ d
  have := P.isUniformAddGroup_locUniformSpace _ _ _ d
  have := P.isTopologicalRing_locUniformSpace _ _ _ d
  have := P.continuousSMul_locUniformSpace _ _ _ d
  have := uniformContinuousConstSMul_of_continuousConstSMul B A
  letI := faceModuleUniformSpace f P M hf p S
  have : IsModuleTopology A N := by
    rw [faceModuleUniformSpace_toTopologicalSpace, P.locUniformSpace_toTopologicalSpace,
      P.locTopology_congr _ _ _ _ _ (hasDenominatorPower f P hf p S) d (by simp),
      ← faceTopology_eq_locTopology f P hf p S]
    exact isModuleTopology_faceModuleTopology f P M hf p S
  have := IsModuleTopology.toContinuousSMul A N
  have := uniformContinuousConstSMul_of_continuousConstSMul A N
  let Q := P.localizationUniform _ _ _ d
  have : IsNoetherianRing Q.ringOfDefinition := by
    rw [PairOfDefinition.localizationUniform_ringOfDefinition]
    exact P.isNoetherianRing_locSubring (Finset.finite_toSet _) _ _
  letI := moduleTopology (Completion A) (Completion A ⊗[B] M)
  letI := Q.completionModule (M := N)
  exact (Q.completedBaseChange (LocalizedModule.isBaseChange _ M)).symm.toContinuousAddEquiv

/-- A fraction `m/s` on the algebraic face maps to `(1/s) ⊗ m`. -/
@[simp]
theorem completedFaceTensorHomeomorph_coe_mk (m : M)
    (s : Submonoid.powers (∏ i ∈ S, f i)) :
    completedFaceTensorHomeomorph f P M hf p S (mk m s : completedFace f P M hf p S) =
      (Localization.mk 1 s : faceRatLoc f P hf p S) ⊗ₜ[B] m := by
  have he : mk m s = Localization.mk 1 s • mkLinearMap _ M m := by
    rw [mkLinearMap_apply, mk_smul_mk, one_smul, mul_one]
  simp only [he, completedFaceTensorHomeomorph, ContinuousLinearEquiv.toContinuousAddEquiv_coe,
    PairOfDefinition.completedBaseChange_symm_coe_smul]

/-- A module element with denominator one extends to the same generator on the face. -/
@[simp high]
theorem completedFaceTensorHomeomorph_coe_mk_one (m : M) :
    completedFaceTensorHomeomorph f P M hf p S
        (mk m (1 : Submonoid.powers (∏ i ∈ S, f i)) : completedFace f P M hf p S) =
      (1 : faceRatLoc f P hf p S) ⊗ₜ[B] m := by
  let := P.locUniformSpace _ _ _ (hasDenominatorPower_toFinset f P hf p S)
  rw [completedFaceTensorHomeomorph_coe_mk, Localization.mk_one_eq_algebraMap, map_one]
  exact congrArg (fun a : faceRatLoc f P hf p S ↦ a ⊗ₜ[B] m)
    (Completion.coe_one (Localization.Away (∏ i ∈ S, f i)))

/-- On the original localization the comparison respects the base ring action. -/
@[simp]
theorem completedFaceTensorHomeomorph_coe_smul (b : B)
    (x : LocalizedModule (.powers (∏ i ∈ S, f i)) M) :
    completedFaceTensorHomeomorph f P M hf p S (↑(b • x) : completedFace f P M hf p S) =
      b • completedFaceTensorHomeomorph f P M hf p S (x : completedFace f P M hf p S) := by
  induction x using LocalizedModule.induction_on with
  | _ m s =>
    rw [smul'_mk, completedFaceTensorHomeomorph_coe_mk, completedFaceTensorHomeomorph_coe_mk,
      tmul_smul]

/-- Restriction of algebraic sections becomes change of coefficients on tensors.
The formula holds for any algebra homomorphism between the two completed face rings. -/
theorem completedFaceTensorHomeomorph_coe_restriction
    {U : Finset ι} (hUS : U ⊆ S) (q : ℕ)
    (ρ : faceRatLoc f P hf p U →ₐ[B] faceRatLoc f P hf q S)
    (x : LocalizedModule (.powers (∏ i ∈ U, f i)) M) :
    completedFaceTensorHomeomorph f P M hf q S
        (↑(cechLocalizationRestriction M f hUS x) :
          completedFace f P M hf q S) =
      ρ.toLinearMap.rTensor M (completedFaceTensorHomeomorph f P M hf p U x) := by
  induction x using LocalizedModule.induction_on with
  | _ m s =>
    have hu : IsUnit (algebraMap B (faceRatLoc f P hf p U) s.val) := by
      obtain ⟨n, hn⟩ := s.property
      rw [← hn, map_pow]
      exact (isUnit_algebraMap_ratLoc _ _ _ _).pow n
    have hu' := hu.map ρ
    rw [AlgHom.commutes] at hu'
    apply hu'.smul_left_cancel.mp
    have h : s.val • mk m s = mk m 1 := by
      rw [smul'_mk]
      exact mk_cancel s m
    -- Clear the denominator on both sides before comparing the two images of m.
    simp only [IsScalarTower.algebraMap_smul, ← map_smul (ρ.toLinearMap.rTensor M),
      ← completedFaceTensorHomeomorph_coe_smul, ← map_smul (cechLocalizationRestriction M f hUS),
      h, cechLocalizationRestriction_mk]
    simp only [completedFaceTensorHomeomorph_coe_mk_one, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, map_one]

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
  exact (completedTermPi f P M hf p).trans (ContinuousAddEquiv.mk'
    (Homeomorph.piCongrRight fun S ↦ (e S).toHomeomorph)
    fun x y ↦ funext fun S ↦ map_add (e S) (x S) (y S))

/-- The coordinate on a face is the single-face comparison of that completed coordinate. -/
@[simp]
theorem completedTermTensorHomeomorph_apply (x : completedTerm f P M hf p)
    (S : {S : Finset ι // S.card = p + 1}) :
    completedTermTensorHomeomorph f P M hf p x S =
      completedFaceTensorHomeomorph f P M hf p S.val (completedTermPi f P M hf p x S) :=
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
      (((continuous_apply S).comp (completedTermPi f P M hf (p + 1)).continuous).comp
        (continuous_completedDifferential f P M hf p))
  · apply continuous_finsetSum
    intro a _
    let := faceTensorTopology f P M hf p (S.val.erase a.val)
    let ρ := faceRatLocRestriction f P hf p S.val a
    let U : {U : Finset ι // U.card = p + 1} :=
      ⟨S.val.erase a.val, by rw [Finset.card_erase_of_mem a.property, S.property]; rfl⟩
    have hproj := (continuous_apply U).comp (completedTermPi f P M hf p).continuous
    have hcoe := (completedFaceTensorHomeomorph f P M hf p U.val).continuous.comp hproj
    exact ((ρ.toAlgHom.continuous_rTensor (M := M) ρ.continuous).comp hcoe).const_smul
      (((-1) ^ (S.val.filter (· < a.val)).card) : B)
  · intro y
    let := faceModuleUniformSpace f P M hf (p + 1) S.val
    simp only [completedDifferential_coe, completedTermPi_coe, cechLocalizationDifferential_apply]
    rw [← Completion.toCompl_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Completion.toCompl_apply, completedFaceTensorHomeomorph_coe_smul,
      completedFaceTensorHomeomorph_coe_restriction f P M hf p S.val
        (S.val.erase_subset a.val) (p + 1)
        (faceRatLocRestriction f P hf p S.val a).toAlgHom]

end TauCeti.Huber.NoetherianCech
