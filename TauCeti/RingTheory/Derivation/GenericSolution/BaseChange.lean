/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.Derivation.GenericSolution.Bounded
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RingTheory.PowerSeries.GaussNorm.BaseChange
import TauCeti.RingTheory.PowerSeries.Independence

/-!
# Base change of generic solutions

Let `F` be a commutative differential ℚ-algebra and `L` a commutative differential
`F`-algebra. For any differential module over `F`, scalar extension of formal solutions
acts on initial values by `TauCeti.Module.Dual.baseChangeEvaluation`. For finite projective
modules this map on duals is an equivalence.
On vectors `1 ⊗ v` it simply extends coefficients.
On `a ⊗ v` there is an additional factor, the generic Taylor expansion of `a`.

We compare the subspaces of bounded and open-disc solutions under isometric field extension.
For descent, write a formal solution as a finite sum with linearly independent scalars. Gauss
bounds descend to each summand separately. For ascent the Taylor expansions of scalars must
themselves belong to the respective series rings.

The resulting equivalences `boundedSolutionsBaseChangeEquiv` and
`openDiscSolutionsBaseChangeEquiv` evaluate on pure tensors by the same formula.
The common kernel of bounded solutions also commutes with base change
(`boundedKernel_baseChange`), giving a horizontal comparison
`boundedQuotientBaseChangeEquiv` of the maximally bounded quotients.

## References

* N. Tsuzuki, *Minimal slope conjecture of F-isocrystals*, arXiv:1910.03871v3,
  Proposition 3.14 and Corollary 3.15.
* S. Ohkubo, *Logarithmic growth filtrations for (φ,∇)-modules over the bounded Robba ring*,
  arXiv:1809.04065v1, Lemma 7.10.
-/

public section

open Module PowerSeries TensorProduct
open scoped Differential

namespace TauCeti.IsDifferentialModuleMap

noncomputable section

universe v

section Algebraic

variable {F : Type*} [CommRing F] [Algebra ℚ F] [Differential F]
  {L : Type v} [CommRing L] [Algebra ℚ L] [Differential L] [Algebra F L]
  [DifferentialAlgebra F L]
  {V : Type*} [AddCommGroup V] [Module F V]
  {D : V →+ V} (hD : IsDifferentialModuleMap F D)
  {S : Submodule F F⟦X⟧} {T : Submodule L L⟦X⟧}

variable (L S) in
/-- Scalar extension of generic solutions with values in `S`, viewed as formal solutions
of the extended differential module. -/
def genericSolutionsBaseChange :
    L ⊗[F] genericSolutions S D →ₗ[L]
      ((L ⊗[F] V) →ₛₗ[genericTaylor L] L⟦X⟧) :=
  (genericSolutions ⊤ (hD.baseChangeMap L)).subtype ∘ₗ
    (hD.baseChange L).formalSolutionsEquivDual.symm.toLinearMap ∘ₗ
    Module.Dual.baseChangeEvaluation ∘ₗ
    (initialValue.domRestrict (genericSolutions S D)).baseChange L

/-- Extending a tensor of generic solutions gives a horizontal map. -/
theorem genericSolutionsBaseChange_mem (x : L ⊗[F] genericSolutions S D) :
    hD.genericSolutionsBaseChange L S x ∈ genericSolutions ⊤ (hD.baseChangeMap L) := by
  rw [genericSolutionsBaseChange, LinearMap.comp_apply]
  exact Subtype.property _

private theorem genericSolutionsBaseChange_tmul_one_tmul
    (c : L) (f : genericSolutions S D) (v : V) :
    hD.genericSolutionsBaseChange L S (c ⊗ₜ[F] f) (1 ⊗ₜ[F] v) =
      c • PowerSeries.map (algebraMap F L) (f.val v) := by
  have hiter : Function.Semiconj (TensorProduct.mk F L V 1) D (hD.baseChangeMap L) :=
    fun w ↦ (hD.baseChangeMap_one_tmul L w).symm
  ext n
  simp only [genericSolutionsBaseChange, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul, coe_formalSolutionsEquivDual_symm_apply,
    coeff_formalSolution, coeff_smul, coeff_map]
  rw [← TensorProduct.mk_apply (1 : L) v, ← hiter.iterate_right n v,
    TensorProduct.mk_apply, Module.Dual.baseChangeEvaluation_tmul, mul_one,
    coeff_apply_of_mem_genericSolutions f.property]
  simp only [LinearMap.domRestrict_apply, initialValue_apply, map_rat_smul, smul_eq_mul,
    mul_smul_comm]

/-- A scalar in the vector argument acts on the extended solution by its Taylor expansion. -/
@[simp]
theorem genericSolutionsBaseChange_tmul_tmul (c : L) (f : genericSolutions S D) (a : L) (v : V) :
    hD.genericSolutionsBaseChange L S (c ⊗ₜ[F] f) (a ⊗ₜ[F] v) =
      genericTaylor L a * (c • PowerSeries.map (algebraMap F L) (f.val v)) := by
  rw [← genericSolutionsBaseChange_tmul_one_tmul, ← smul_eq_mul, ← LinearMap.map_smulₛₗ,
    smul_tmul', smul_eq_mul, mul_one]

/-- Flat scalar extension of solutions of a finite module is injective even with a
restriction on their values. -/
theorem genericSolutionsBaseChange_injective [Module.Finite F V] [Module.Flat F L] :
    Function.Injective (hD.genericSolutionsBaseChange L S) := by
  -- Pull back along a finite free cover, where evaluation is an equivalence.
  have heval : Function.Injective
      (Module.Dual.baseChangeEvaluation (R := F) (M := V) (A := L)) := by
    obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' F V
    apply Function.Injective.of_comp (f := (q.baseChange L).dualMap)
    rw [← LinearMap.coe_comp, ← q.baseChangeEvaluation_comp_baseChange_dualMap,
      ← Module.Dual.baseChangeEvaluationEquiv_toLinearMap, LinearMap.coe_comp,
      LinearMap.baseChange_eq_lTensor]
    exact Module.Dual.baseChangeEvaluationEquiv.injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap _
        (LinearMap.dualMap_injective_of_surjective hq))
  simp only [genericSolutionsBaseChange, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  refine Subtype.val_injective.comp (LinearEquiv.injective _ |>.comp (heval.comp ?_))
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ initialValue_domRestrict_injective

private theorem range_genericSolutionsBaseChange_top_of_surjective
    (hsurj : Function.Surjective (dualTensorHom F V L)) :
    LinearMap.range (hD.genericSolutionsBaseChange L ⊤) =
      genericSolutions ⊤ (hD.baseChangeMap L) := by
  have heval : LinearMap.range
      (Module.Dual.baseChangeEvaluation (R := F) (M := V) (A := L)) = ⊤ := by
    apply LinearMap.range_eq_top.2
    intro f
    obtain ⟨x, rfl⟩ := ((LinearMap.liftBaseChangeEquiv L).surjective.comp hsurj) f
    refine ⟨TensorProduct.comm F _ _ x, ?_⟩
    simp only [Function.comp_apply]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul φ a =>
      apply LinearMap.ext_one_tmul
      intro v
      simp [Algebra.smul_def, mul_comm]
  have hinit : initialValue.domRestrict (genericSolutions (⊤ : Submodule F F⟦X⟧) D) =
      hD.formalSolutionsEquivDual.toLinearMap :=
    LinearMap.ext fun f ↦ (hD.formalSolutionsEquivDual_apply f).symm
  simp only [genericSolutionsBaseChange, hinit, LinearMap.range_comp, LinearMap.range_baseChange,
    Submodule.baseChange_top, Submodule.map_top, LinearEquiv.range, heval, Submodule.range_subtype]

variable [Module.Finite F V]

/-- Every formal solution of a finite projective module after scalar extension comes from
the tensor product of the original formal solutions. -/
theorem range_genericSolutionsBaseChange_top [Module.Projective F V] :
    LinearMap.range (hD.genericSolutionsBaseChange L ⊤) =
      genericSolutions ⊤ (hD.baseChangeMap L) :=
  hD.range_genericSolutionsBaseChange_top_of_surjective dualTensorHom_bijective.surjective

/-- A criterion for scalar extension to identify two spaces of generic solutions when
`L` is free as an `F`-module.
It suffices that Taylor multiples of extended values belong to `T` and that membership in
`T` descends through linear combinations with independent coefficients. -/
theorem range_genericSolutionsBaseChange [Module.Free F L]
    (hup : ∀ a : L, ∀ p ∈ S, genericTaylor L a * PowerSeries.map (algebraMap F L) p ∈ T)
    (hdown : ∀ {ι : Type v} [Fintype ι] {b : ι → L}, LinearIndependent F b →
      ∀ p : ι → F⟦X⟧, (∑ i, b i • PowerSeries.map (algebraMap F L) (p i)) ∈ T →
        ∀ i, p i ∈ S) :
    LinearMap.range (hD.genericSolutionsBaseChange L S) =
      genericSolutions T (hD.baseChangeMap L) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine mem_genericSolutions_iff_top.2 ⟨hD.genericSolutionsBaseChange_mem x, fun y ↦ ?_⟩
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => rw [map_add, LinearMap.add_apply]; exact T.add_mem hx hz
    | tmul c f =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => rw [map_add]; exact T.add_mem hy hz
      | tmul a w =>
        rw [genericSolutionsBaseChange_tmul_tmul, mul_smul_comm]
        exact T.smul_mem c (hup a _ (mem_genericSolutions.1 f.property w).1)
  intro f hf
  have htop := (mem_genericSolutions_iff_top.1 hf).1
  rw [← hD.range_genericSolutionsBaseChange_top_of_surjective
    dualTensorHom_bijective_of_finite_left_projective_right.surjective] at htop
  obtain ⟨x, rfl⟩ := htop
  let b := Module.Free.chooseBasis F L
  obtain ⟨g, hx⟩ := TensorProduct.eq_repr_basis_left b x
  rw [Finsupp.sum, ← Finset.sum_coe_sort] at hx
  subst x
  have hg (i : g.support) : (g i).val ∈ genericSolutions S D := by
    refine mem_genericSolutions_iff_top.2 ⟨(g i).property, fun w ↦ ?_⟩
    have hw := (mem_genericSolutions.1 hf (1 ⊗ₜ[F] w)).1
    simp only [map_sum, LinearMap.sum_apply, genericSolutionsBaseChange_tmul_one_tmul] at hw
    exact hdown (b.linearIndependent.comp (fun j : g.support ↦ j.val) Subtype.val_injective)
      (fun j ↦ (g j).val w) hw i
  refine ⟨∑ i : g.support, b i ⊗ₜ[F] (⟨(g i).val, hg i⟩ : genericSolutions S D), ?_⟩
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply LinearMap.ext_one_tmul
  intro w
  simp only [genericSolutionsBaseChange_tmul_one_tmul]

end Algebraic

variable {F : Type*} [NontriviallyNormedField F] [CharZero F] [Differential F]
  [CompleteSpace F]
  {L : Type v} [NormedField L] [CharZero L] [Differential L]
  [NormedAlgebra F L] [DifferentialAlgebra F L]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {D : V →+ V} (hD : IsDifferentialModuleMap F D)

section Bounded

variable [IsUltrametricDist F] [IsUltrametricDist L]
  (hL : ∀ a : L, genericTaylor L a ∈ HasGaussNorm.submodule L 1)

/-- **Bounded generic solutions commute with base change** when scalars in the extension
have bounded Taylor expansions. Neither solvability nor a Frobenius structure is needed. -/
def boundedSolutionsBaseChangeEquiv :
    L ⊗[F] boundedSolutions F D ≃ₗ[L] boundedSolutions L (hD.baseChangeMap L) :=
  LinearEquiv.ofInjective _ hD.genericSolutionsBaseChange_injective ≪≫ₗ
    LinearEquiv.ofEq _ _ (hD.range_genericSolutionsBaseChange
      (S := HasGaussNorm.submodule F 1) (T := HasGaussNorm.submodule L 1)
      (fun a p hp ↦ by
        rw [HasGaussNorm.mem_submodule]
        refine TauCeti.PowerSeries.hasGaussNorm_mul zero_le_one
          (HasGaussNorm.mem_submodule.1 (hL a)) ?_
        rwa [hasGaussNorm_map_algebraMap_iff, ← HasGaussNorm.mem_submodule])
      (fun hb p hp i ↦ HasGaussNorm.mem_submodule.2
        ((hb.hasGaussNorm_sum_smul_map_iff p zero_le_one).1
          (HasGaussNorm.mem_submodule.1 hp) i)))

@[simp]
theorem boundedSolutionsBaseChangeEquiv_tmul_apply_tmul (c : L) (f : boundedSolutions F D)
    (a : L) (w : V) :
    (hD.boundedSolutionsBaseChangeEquiv hL (c ⊗ₜ[F] f)).val (a ⊗ₜ[F] w) =
      genericTaylor L a * (c • PowerSeries.map (algebraMap F L) (f.val w)) := by
  simp [boundedSolutionsBaseChangeEquiv]

include hL in
/-- **The kernel of bounded solutions commutes with scalar extension.** The equality holds
inside the extended module. The scalar Taylor bound `hL` suffices without a separate
operator-norm hypothesis on either derivation. -/
theorem boundedKernel_baseChange :
    boundedKernel L (hD.baseChangeMap L) = (boundedKernel F D).baseChange L := by
  let e := hD.boundedSolutionsBaseChangeEquiv hL
  refine le_antisymm ?_ (Submodule.baseChange_le_iff_le_comap.2 ?_)
  · intro x hx
    let b := Basis.ofVectorSpace F L
    obtain ⟨g, rfl⟩ := TensorProduct.eq_repr_basis_left b x
    rw [Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.tmul_mem_baseChange_of_mem _ ?_
    apply mem_boundedKernel.2
    intro f hf
    -- The Taylor factors are independent over the full series ring of the base field.
    have ht : LinearIndependent F⟦X⟧ (fun j ↦ genericTaylor L (b j)) :=
      LinearIndependent.powerSeries_of_constantCoeff (by simpa using b.linearIndependent)
    apply linearIndependent_iff'.1 ht g.support (fun j ↦ f (g j)) _ i hi
    have hz := mem_boundedKernel.1 hx _ (e (1 ⊗ₜ[F] ⟨f, hf⟩)).property
    simpa [e, Finsupp.sum, Algebra.smul_def, PowerSeries.algebraMap_apply'', mul_comm] using hz
  · intro w hw
    apply mem_boundedKernel.2
    intro f hf
    obtain ⟨x, hx⟩ := e.surjective ⟨f, hf⟩
    rw [← Subtype.coe_mk f hf, ← hx]
    clear hx
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, Submodule.coe_add, LinearMap.add_apply, hx, hy, add_zero]
    | tmul c g => simp [e, mem_boundedKernel.1 hw _ g.property]

/-- **Scalar extension of the maximally bounded quotient**, induced by the canonical
tensor product comparison. -/
def boundedQuotientBaseChangeEquiv :
    L ⊗[F] (V ⧸ boundedKernel F D) ≃ₗ[L]
      (L ⊗[F] V) ⧸ boundedKernel L (hD.baseChangeMap L) :=
  AlgebraTensorModule.tensorQuotientEquiv (R := F) L F L (boundedKernel F D) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (hD.boundedKernel_baseChange hL).symm

@[simp]
theorem boundedQuotientBaseChangeEquiv_tmul_mk (a : L) (w : V) :
    hD.boundedQuotientBaseChangeEquiv hL (a ⊗ₜ[F] Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (a ⊗ₜ[F] w) := by
  rw [boundedQuotientBaseChangeEquiv, LinearEquiv.trans_apply,
    AlgebraTensorModule.tensorQuotientEquiv_apply_tmul]
  exact Submodule.quotEquivOfEq_mk _ _ (hD.boundedKernel_baseChange hL).symm _

@[simp]
theorem boundedQuotientBaseChangeEquiv_symm_mk_tmul (a : L) (w : V) :
    (hD.boundedQuotientBaseChangeEquiv hL).symm (Submodule.Quotient.mk (a ⊗ₜ[F] w)) =
      a ⊗ₜ[F] Submodule.Quotient.mk w := by
  rw [LinearEquiv.symm_apply_eq, boundedQuotientBaseChangeEquiv_tmul_mk]

/-- The canonical comparison of maximally bounded quotients is horizontal. -/
theorem boundedQuotientBaseChangeEquiv_baseChangeMap (x : L ⊗[F] (V ⧸ boundedKernel F D)) :
    hD.boundedQuotientBaseChangeEquiv hL (hD.boundedQuotient.baseChangeMap L x) =
      boundedQuotientDifferential L (hD.baseChangeMap L)
        (hD.boundedQuotientBaseChangeEquiv hL x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a w =>
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    simp

end Bounded

section OpenDisc

variable (hL : ∀ a : L, genericTaylor L a ∈ OnOpenDisc.submodule L 1)

/-- **Open-disc generic solutions commute with base change** when the generic Taylor
expansions over the extension converge on the open unit disc. -/
def openDiscSolutionsBaseChangeEquiv :
    L ⊗[F] openDiscSolutions F D ≃ₗ[L] openDiscSolutions L (hD.baseChangeMap L) :=
  LinearEquiv.ofInjective _ hD.genericSolutionsBaseChange_injective ≪≫ₗ
    LinearEquiv.ofEq _ _ (hD.range_genericSolutionsBaseChange
      (S := OnOpenDisc.submodule F 1) (T := OnOpenDisc.submodule L 1)
      (fun a p hp ↦ by
        rw [OnOpenDisc.mem_submodule]
        exact (OnOpenDisc.mem_submodule.1 (hL a)).mul
          ((OnOpenDisc.mem_submodule.1 hp).map _ (C := 1) (by simp)))
      (fun hb p hp i ↦ by
        rw [OnOpenDisc.mem_submodule, onOpenDisc_iff_forall_hasGaussNorm] at hp ⊢
        exact fun r hr hr' ↦ (hb.hasGaussNorm_sum_smul_map_iff p hr.le).1 (hp r hr hr') i))

@[simp]
theorem openDiscSolutionsBaseChangeEquiv_tmul_apply_tmul (c : L) (f : openDiscSolutions F D)
    (a : L) (w : V) :
    (hD.openDiscSolutionsBaseChangeEquiv hL (c ⊗ₜ[F] f)).val (a ⊗ₜ[F] w) =
      genericTaylor L a * (c • PowerSeries.map (algebraMap F L) (f.val w)) := by
  simp [openDiscSolutionsBaseChangeEquiv]

end OpenDisc

end

end TauCeti.IsDifferentialModuleMap
