/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.RingTheory.Huber.StandardEtale.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.RingTheory.Extension.Presentation.Submersive
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.GaussValuation
import TauCeti.RingTheory.MvPolynomial.Rescale
import TauCeti.Topology.Algebra.Module.Finite
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Topology.Constructions.Basic

/-!
# Finite étale algebras have standard étale presentations

Let `(A, A⁺)` be a complete Hausdorff Tate pair with pseudouniformiser `ϖ`, and let `S` be a
finite étale `A`-algebra with its natural module topology. Then the pair `(S, S⁺)`, where `S⁺` is
the integral closure of `A⁺`, has a standard étale presentation over `(A, A⁺)`.

The proof takes a submersive presentation `S = A[T₁, …, T_N] / (f₁, …, f_N)`, rescales the
variables by a power of `ϖ` so that they land in `S⁺`, and rescales the equations so that their
coefficients lie in `A⁺`. The inverse of the presenting map comes from the algebraic presentation,
and it is continuous because `S` carries the module topology.

## Main results

* `TauCeti.Huber.StandardEtalePresentation.nonempty_of_finite_etale`: the existence theorem.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Vieweg (1996), §1.7.
-/

public section

open Filter Topology MvPolynomial

namespace TauCeti.Huber

namespace StandardEtalePresentation

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

section Algebraic

variable {ι σ : Type*}

/-- The relations of the presentation of `S` whose generators are those of `P` multiplied by the
unit `a`; the `j`-th relation is also multiplied by the unit `b j`. -/
private noncomputable def rescaledRelation (P : Algebra.Presentation A S ι σ) (a : Aˣ) (b : σ → Aˣ)
    (j : σ) : MvPolynomial ι A :=
  (b j : A) • rescale (fun _ ↦ (↑a⁻¹ : A)) (P.relation j)

private theorem aeval_smul_val_surjective (P : Algebra.Presentation A S ι σ) (a : Aˣ) :
    Function.Surjective (aeval (R := A) fun i ↦ (a : A) • P.val i) := fun s ↦
  ⟨rescale (fun _ ↦ (↑a⁻¹ : A)) (P.σ s), by
    simp only [aeval_rescale, smul_smul, Units.inv_mul, one_smul, P.aeval_val_σ]⟩

private theorem ker_aeval_smul_val (P : Algebra.Presentation A S ι σ) (a : Aˣ) (b : σ → Aˣ) :
    RingHom.ker (aeval fun i ↦ (a : A) • P.val i : MvPolynomial ι A →ₐ[A] S).toRingHom =
      Ideal.span (Set.range (rescaledRelation P a b)) := by
  have h : RingHom.ker (aeval fun i ↦ (a : A) • P.val i : MvPolynomial ι A →ₐ[A] S).toRingHom =
      (Ideal.span (Set.range P.relation) : Ideal (MvPolynomial ι A)).comap
        (rescale fun _ ↦ (a : A) : MvPolynomial ι A →ₐ[A] MvPolynomial ι A) := by
    ext p
    simp only [Ideal.mem_comap, P.span_range_relation_eq_ker,
      Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_rescale]
  rw [h, comap_rescale fun _ ↦ a.mul_inv, Ideal.map_span, ← Set.range_comp,
    Ideal.span_range_eq_iSup, Ideal.span_range_eq_iSup]
  simp only [rescaledRelation, smul_eq_C_mul, Function.comp_apply, RingHom.coe_coe,
    Ideal.span_singleton_mul_left_unit ((b _).isUnit.map C)]

/-- The Jacobian of the rescaled relations is a unit of `S`. -/
private theorem isUnit_map_jacobian [TopologicalSpace A] [NonarchimedeanRing A] {N : ℕ}
    (P : Algebra.SubmersivePresentation A S (Fin N) (Fin N)) (hP : P.map = id) (a : Aˣ)
    (b : Fin N → Aˣ) (π : tateSeries N A →ₐ[A] S)
    (hX : ∀ i, π (tateSeries.X N A i) = (a : A) • P.val i) :
    IsUnit (π (tateSeries.jacobian fun j ↦
      aeval (tateSeries.X N A) (rescaledRelation P.toPresentation a b j))) := by
  have hπ (p : MvPolynomial (Fin N) A) :
      π (aeval (tateSeries.X N A) (rescale (fun _ ↦ (↑a⁻¹ : A)) p)) = algebraMap P.Ring S p := by
    rw [comp_aeval_apply, aeval_rescale, P.algebraMap_apply]
    simp only [hX, smul_smul, Units.inv_mul, one_smul]
  have hmat : π.mapMatrix (tateSeries.jacobianMatrix fun j ↦
      aeval (tateSeries.X N A) (rescaledRelation P.toPresentation a b j)) =
      Matrix.of fun i j ↦ algebraMap A S (b i) *
        (algebraMap A S ↑a⁻¹ • ((algebraMap P.Ring S).mapMatrix P.jacobiMatrix).transpose) i j := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.transpose_apply, tateSeries.jacobianMatrix_apply,
      tateSeries.pderiv_aeval_X, rescaledRelation, map_smul, pderiv_rescale, map_mul, aeval_C,
      AlgHom.commutes, hπ, Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hP, id_eq,
      smul_eq_mul]
    exact Algebra.smul_def _ _
  have hb : IsUnit (∏ i, algebraMap A S (b i)) := by
    rw [← map_prod, ← Units.coe_prod]
    exact (∏ i, b i).isUnit.map _
  rw [tateSeries.jacobian_def, AlgHom.map_det, hmat, Matrix.det_mul_column, Matrix.det_smul,
    Matrix.det_transpose, ← RingHom.map_det, ← P.jacobian_eq_jacobiMatrix_det]
  exact hb.mul (((a⁻¹.isUnit.map (algebraMap A S)).pow _).mul P.jacobian_isUnit)

end Algebraic

/-- Let the polynomials `G` generate the relations between the elements `π T₁, …, π T_N`, and let
these elements generate the `A`-algebra `S`. Then `A⟨T⟩ → A⟨T⟩ / I`, with `I` the closed ideal
generated by `G`, factors through `π` by a continuous injection. -/
private theorem exists_continuous_injective_comp_eq_mk [TopologicalSpace A] [NonarchimedeanRing A]
    [TopologicalSpace S] [IsModuleTopology A S] [T1Space S] {N : ℕ} {κ : Type*}
    {G : κ → MvPolynomial (Fin N) A} {y : Fin N → S}
    (hy : Function.Surjective (aeval (R := A) y))
    (hG : RingHom.ker (aeval y : MvPolynomial (Fin N) A →ₐ[A] S).toRingHom =
      Ideal.span (Set.range G))
    {π : tateSeries N A →ₐ[A] S} (hπ : Continuous π) (hX : ∀ i, π (tateSeries.X N A i) = y i)
    {I : Ideal (tateSeries N A)}
    (hI : I = (Ideal.span (Set.range fun j ↦ aeval (tateSeries.X N A) (G j))).closure) :
    ∃ ψ : S →ₐ[A] tateSeries N A ⧸ I,
      Continuous ψ ∧ Function.Injective ψ ∧ ∀ f, ψ (π f) = Ideal.Quotient.mk I f := by
  have _ : IsClosed (I : Set (tateSeries N A)) := by
    rw [hI, Ideal.coe_closure]
    exact isClosed_closure
  have hπy (p : MvPolynomial (Fin N) A) : π (aeval (tateSeries.X N A) p) = aeval y p := by
    simp only [comp_aeval_apply, hX]
  have hIπ : I ≤ RingHom.ker (π : tateSeries N A →+* S) := by
    rw [hI]
    refine Ideal.closure_le_ker_of_continuous hπ (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_coe, hπy]
    exact RingHom.mem_ker.mp (hG.ge (Ideal.subset_span ⟨j, rfl⟩))
  have hker : RingHom.ker (aeval y : MvPolynomial (Fin N) A →ₐ[A] S).toRingHom ≤
      RingHom.ker ((Ideal.Quotient.mkₐ A I).comp (aeval (tateSeries.X N A)) :
        MvPolynomial (Fin N) A →ₐ[A] tateSeries N A ⧸ I).toRingHom := by
    rw [hG, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, hI]
    exact subset_closure (Ideal.subset_span ⟨j, rfl⟩)
  let ψ : S →ₐ[A] tateSeries N A ⧸ I := AlgHom.liftOfSurjective (aeval y) hy _ hker
  have hψy (p : MvPolynomial (Fin N) A) :
      ψ (aeval y p) = Ideal.Quotient.mk I (aeval (tateSeries.X N A) p) :=
    AlgHom.liftOfSurjective_apply _ hy _ hker p
  have hmk : Continuous (Ideal.Quotient.mk I) := (QuotientRing.isOpenQuotientMap_mk I).continuous
  have hA : Continuous (algebraMap A (tateSeries N A)) := by
    rw [algebraMap_weightedRestrictedSubring]
    exact continuous_weightedC isWeightFamily_one_weight
  have hψ : Continuous ψ := IsModuleTopology.continuous_of_ringHom (R := A)
    (ψ : S →+* tateSeries N A ⧸ I) ((hmk.comp hA).congr fun a ↦ (ψ.commutes a).symm)
  have hψπ : (ψ : S →+* tateSeries N A ⧸ I).comp (π : tateSeries N A →+* S) =
      Ideal.Quotient.mk I := by
    refine weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight
      (hψ.comp hπ) hmk (fun a ↦ ?_) fun i ↦ ?_
    · rw [← algebraMap_weightedRestrictedSubring, RingHom.comp_apply, RingHom.coe_coe,
        RingHom.coe_coe, AlgHom.commutes, AlgHom.commutes, Ideal.Quotient.mk_algebraMap]
    · rw [← tateSeries.X_eq_weightedX, RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, hX,
        ← aeval_X (R := A) y i, hψy, aeval_X]
  refine ⟨ψ, hψ, Function.LeftInverse.injective
    (g := Ideal.Quotient.lift I (π : tateSeries N A →+* S) fun _ hx ↦ RingHom.mem_ker.mp (hIπ hx))
    fun s ↦ ?_,
    RingHom.congr_fun hψπ⟩
  obtain ⟨p, rfl⟩ := hy s
  rw [hψy, Ideal.Quotient.lift_mk, RingHom.coe_coe, hπy]

/-- If `π : A⟨T⟩ → S` maps `A⁺⟨T⟩` into `S⁺`, then `S⁺` is the integral closure of the image. -/
private theorem mem_finiteAlgebra_plus_iff [TopologicalSpace A] [IsTopologicalRing A]
    [IsHuberRing A] [Module.Finite A S] [TopologicalSpace S] [IsModuleTopology A S]
    [IsTopologicalRing S] [IsHuberRing S] {N : ℕ} (Aplus : Pair A) (π : tateSeries N A →ₐ[A] S)
    (hπ : ∀ f ∈ tateSeriesPlus N A Aplus.plus, π f ∈ (Aplus.finiteAlgebra S).plus) (c : S) :
    c ∈ (Aplus.finiteAlgebra S).plus ↔
      ((tateSeriesPlus N A Aplus.plus).map (π : tateSeries N A →+* S)).subtype.IsIntegralElem
        c := by
  have := (Aplus.finiteAlgebra S).isRingOfIntegralElements.isIntegrallyClosedIn
  have hA : Aplus.plus.map (algebraMap A S) ≤
      (tateSeriesPlus N A Aplus.plus).map (π : tateSeries N A →+* S) := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, algebraMap_mem_tateSeriesPlus_iff.mpr ha, π.commutes a⟩
  refine ⟨fun hc ↦ RingHom.IsIntegralElem.of_comp (f := Subring.inclusion hA)
    ((Pair.mem_finiteAlgebra_plus Aplus S).mp hc), fun hc ↦
    Subring.integralClosure_subring_le_iff.mpr ?_ ((mem_integralClosure_iff _ _).mpr hc)⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hπ f hf

/-- Elements `q₁, …, q_N` of `S⁺` define a continuous `A`-algebra map `A⟨T⟩ → S` with `Tᵢ ↦ qᵢ`, and
it maps `A⁺⟨T⟩` into `S⁺`. -/
private theorem exists_algHom_X_eq [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [Module.Finite A S] [TopologicalSpace S]
    [IsModuleTopology A S] [IsTopologicalRing S] [IsHuberRing S] [T2Space S] (Aplus : Pair A)
    {N : ℕ} (q : Fin N → (Aplus.finiteAlgebra S).plus) :
    ∃ π : tateSeries N A →ₐ[A] S, Continuous π ∧ (∀ i, π (tateSeries.X N A i) = q i) ∧
      ∀ f ∈ tateSeriesPlus N A Aplus.plus, π f ∈ (Aplus.finiteAlgebra S).plus := by
  have _ : FirstCountableTopology A :=
    have : (uniformity A).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    inferInstance
  let _ : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  have _ : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace S := completeSpace_of_isModuleTopology (A := A)
  let z := tateSeriesPair.evalHom (Pair.finiteAlgebra.algebraHom Aplus S) q
  have hC (a : A) : z.toRingHom (algebraMap A (tateSeries N A) a) = algebraMap A S a := by
    simp [z, tateSeriesPair.toRingHom_evalHom, algebraMap_weightedRestrictedSubring,
      coe_weightedC, Pair.finiteAlgebra.algebraHom_toRingHom]
  have hX (i : Fin N) : z.toRingHom (tateSeries.X N A i) = q i := by
    simp [z, tateSeriesPair.toRingHom_evalHom, tateSeries.X_eq_weightedX, coe_weightedX]
  exact ⟨{ z.toRingHom with commutes' := hC }, z.continuous_toRingHom, hX, fun f hf ↦
    z.map_mem_plus f (by rwa [Pair.weighted_plus_one_weight Aplus])⟩

/-- **Finite étale algebras have standard étale presentations**: if `S` is a finite étale algebra
over the complete Hausdorff Tate ring `A`, carrying its natural module topology, then `(S, S⁺)`,
with `S⁺` the integral closure of `A⁺`, has a standard étale presentation over `(A, A⁺)`. -/
theorem nonempty_of_finite_etale [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] (Aplus : Pair A) {ϖ : A}
    (hϖ : IsPseudoUniformizer ϖ) (S : Type*) [CommRing S] [Algebra A S] [Module.Finite A S]
    [Algebra.Etale A S] [TopologicalSpace S] [IsModuleTopology A S] [IsTopologicalRing S]
    [IsHuberRing S] :
    Nonempty (StandardEtalePresentation Aplus ϖ (Aplus.finiteAlgebra S)) := by
  have _ : Module.FinitePresentation A S :=
    Module.FinitePresentation.of_finite_of_finitePresentation A S
  have _ : Module.Projective A S := Module.Flat.projective_of_finitePresentation
  have _ : T2Space S := by
    have h := t2Space_moduleTopology_of_projective (A := A) (M := S)
    rwa [← eq_moduleTopology A S] at h
  obtain ⟨N, P, hP⟩ := Algebra.Etale.exists_submersivePresentation_map_eq_id A S
  have hS (s : S) : ∀ᶠ n : ℕ in atTop, s * algebraMap A S ϖ ^ n ∈ (Aplus.finiteAlgebra S).plus :=
    eventually_mul_pow_mem_of_isTopologicallyNilpotent
      (hϖ.isTopologicallyNilpotent.map (_root_.continuous_algebraMap A S))
      ((Aplus.finiteAlgebra S).isRingOfIntegralElements.isOpen.mem_nhds (zero_mem _)) s
  -- Rescale the generators into `S⁺` and the relations into `A⁺⟨T⟩`.
  obtain ⟨m, hm⟩ := (eventually_all.mpr fun i ↦ hS (P.val i)).exists
  let a : Aˣ := hϖ.isUnit.unit ^ m
  have ha (i : Fin N) : (a : A) • P.val i ∈ (Aplus.finiteAlgebra S).plus := by
    rw [Algebra.smul_def, mul_comm, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow]
    exact hm i
  choose M hM using fun j ↦ exists_pow_smul_mem_tateSeriesPlus
    Aplus.isRingOfIntegralElements.isOpen hϖ.isTopologicallyNilpotent
    (aeval (tateSeries.X N A) (rescale (fun _ ↦ (↑a⁻¹ : A)) (P.relation j)))
  let b : Fin N → Aˣ := fun j ↦ hϖ.isUnit.unit ^ M j
  obtain ⟨π, hπ, hX, hπplus⟩ := exists_algHom_X_eq Aplus fun i ↦ ⟨_, ha i⟩
  obtain ⟨ψ, hψ, hψinj, hψπ⟩ := exists_continuous_injective_comp_eq_mk
    (aeval_smul_val_surjective P.toPresentation a) (ker_aeval_smul_val P.toPresentation a b)
    hπ hX rfl
  have hπsurj : Function.Surjective π := fun s ↦
    have ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (ψ s)
    ⟨f, hψinj ((hψπ f).trans hf)⟩
  have hπopen : IsOpenMap π := (QuotientRing.isOpenMap_coe _).of_comp_eq_comp IsInducing.id hψ
    hψinj (funext fun f ↦ (hψπ f).symm) (by simp)
  obtain ⟨u, hu⟩ := isUnit_map_jacobian P hP a b π hX
  obtain ⟨k, hk⟩ := (hS ↑u⁻¹).exists
  exact ⟨{
    isPseudoUniformizer := hϖ
    N := N
    F := fun j ↦ aeval (tateSeries.X N A) (rescaledRelation P.toPresentation a b j)
    F_mem_plus := fun j ↦ by
      simpa only [rescaledRelation, map_smul, b, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        using hM j
    k := k
    π := π
    isQuotientMap_π := hπopen.isQuotientMap hπ hπsurj
    ker_π := Ideal.ext fun f ↦ by
      rw [RingHom.mem_ker, RingHom.coe_coe, ← map_eq_zero_iff ψ hψinj, hψπ,
        Ideal.Quotient.eq_zero_iff_mem]
    mem_plus_iff := mem_finiteAlgebra_plus_iff Aplus π hπplus
    exists_unit_π_jacobian := ⟨u, hu, by rw [map_pow, mul_comm]; exact hk⟩ }⟩

end StandardEtalePresentation

end TauCeti.Huber
