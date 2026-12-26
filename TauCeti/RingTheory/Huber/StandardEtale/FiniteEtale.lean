/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.RingTheory.Huber.StandardEtale.Basic
import TauCeti.RingTheory.Extension.Presentation.Rescale
import TauCeti.RingTheory.Extension.Presentation.Submersive
import TauCeti.RingTheory.Huber.Pair.Finite.Basic
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.ModuleTopology

/-!
# Finite étale algebras have standard étale presentations

Let `(A, A⁺)` be a complete Hausdorff Tate pair with pseudouniformiser `ϖ`, and let `S` be a
finite étale `A`-algebra with its natural module topology. Then the pair `(S, S⁺)`, where `S⁺` is
the integral closure of `A⁺`, has a standard étale presentation over `(A, A⁺)`.

The proof takes a submersive presentation `S = A[T₁, …, T_N] / (f₁, …, f_N)`, rescales the
variables by a power of `ϖ` so that they land in `S⁺`, and rescales the equations so that their
coefficients lie in `A⁺`. The rescaled generators define the presenting map `A⟨T₁, …, T_N⟩ → S`.

## Main results

* `TauCeti.Huber.StandardEtalePresentation.nonempty_of_finite_etale`: the existence theorem.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Vieweg (1996), §1.7.
-/

public section

open Filter MvPolynomial

namespace TauCeti.Huber

namespace StandardEtalePresentation

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- The Jacobian of the rescaled relations is a unit of `S`. -/
private theorem isUnit_map_jacobian [TopologicalSpace A] [NonarchimedeanRing A] {N : ℕ}
    (P : Algebra.SubmersivePresentation A S (Fin N) (Fin N)) (hP : P.map = id) (a : Aˣ)
    (b : Fin N → Aˣ) (π : tateSeries N A →ₐ[A] S)
    (hX : ∀ i, π (tateSeries.X N A i) = (a : A) • P.val i) :
    IsUnit (π (tateSeries.jacobian fun j ↦
      aeval (tateSeries.X N A) ((P.toPresentation.rescale (fun _ ↦ a) b).relation j))) := by
  have hπ (p : MvPolynomial (Fin N) A) :
      π (aeval (tateSeries.X N A) (rescale (fun _ ↦ (↑a⁻¹ : A)) p)) = algebraMap P.Ring S p := by
    rw [comp_aeval_apply, aeval_rescale, P.algebraMap_apply]
    simp only [hX, smul_smul, Units.inv_mul, one_smul]
  have hmat : π.mapMatrix (tateSeries.jacobianMatrix fun j ↦
      aeval (tateSeries.X N A) ((P.toPresentation.rescale (fun _ ↦ a) b).relation j)) =
      Matrix.of fun i j ↦ algebraMap A S (b i) *
        (algebraMap A S ↑a⁻¹ • ((algebraMap P.Ring S).mapMatrix P.jacobiMatrix).transpose) i j := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.transpose_apply, tateSeries.jacobianMatrix_apply,
      tateSeries.pderiv_aeval_X, Algebra.Presentation.rescale_relation, map_smul, pderiv_rescale,
      map_mul, aeval_C, AlgHom.commutes, hπ, Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      hP, id_eq, smul_eq_mul]
    exact Algebra.smul_def _ _
  have hb : IsUnit (∏ i, algebraMap A S (b i)) := by
    rw [← map_prod, ← Units.coe_prod]
    exact (∏ i, b i).isUnit.map _
  rw [tateSeries.jacobian_def, AlgHom.map_det, hmat, Matrix.det_mul_column, Matrix.det_smul,
    Matrix.det_transpose, ← RingHom.map_det, ← P.jacobian_eq_jacobiMatrix_det]
  exact hb.mul (((a⁻¹.isUnit.map (algebraMap A S)).pow _).mul P.jacobian_isUnit)

/-- **Finite étale algebras have standard étale presentations**: if `S` is a finite étale algebra
over the complete Hausdorff Tate ring `A`, carrying its natural module topology, then `(S, S⁺)`,
with `S⁺` the integral closure of `A⁺`, has a standard étale presentation over `(A, A⁺)`. -/
theorem nonempty_of_finite_etale [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] (Aplus : Pair A) {ϖ : A}
    (hϖ : IsPseudoUniformizer ϖ) (S : Type*) [CommRing S] [Algebra A S] [Module.Finite A S]
    [Algebra.Etale A S] [TopologicalSpace S] [IsModuleTopology A S] [IsTopologicalRing S]
    [IsHuberRing S] :
    Nonempty (StandardEtalePresentation Aplus ϖ (Aplus.finiteAlgebra S)) := by
  let _ : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  have _ : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ :=
    (Pair.finiteAlgebra.isFiniteEtale_algebraHom Aplus S).completeSpace_and_t2Space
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
  let Q := P.toPresentation.rescale (fun _ ↦ a) b
  let z := Pair.finiteAlgebra.algebraHom Aplus S
  have hz : z.toRingHom = algebraMap A S := Pair.finiteAlgebra.algebraHom_toRingHom Aplus S
  let q (i : Fin N) : (Aplus.finiteAlgebra S).plus := ⟨(a : A) • P.val i, ha i⟩
  let π := tateSeriesPair.evalAlgHom z hz q
  have hX (i : Fin N) : π (tateSeries.X N A i) = (a : A) • P.val i :=
    tateSeriesPair.evalAlgHom_X z hz q i
  have hπ : Continuous π := tateSeriesPair.continuous_evalAlgHom z hz q
  have hXQ (i : Fin N) : π (tateSeries.X N A i) = Q.val i := by
    rw [hX, Algebra.Presentation.rescale_toGenerators, Algebra.Generators.rescale_val]
  obtain ⟨u, hu⟩ := isUnit_map_jacobian P hP a b π hX
  obtain ⟨k, hk⟩ := (hS ↑u⁻¹).exists
  exact ⟨{
    isPseudoUniformizer := hϖ
    N := N
    F := fun j ↦ aeval (tateSeries.X N A) (Q.relation j)
    F_mem_plus := fun j ↦ by
      simpa only [Q, Algebra.Presentation.rescale_relation, map_smul, b, Units.val_pow_eq_pow_val,
        IsUnit.unit_spec] using hM j
    k := k
    π := π
    isQuotientMap_π :=
      (tateSeries.isOpenQuotientMap_of_X_eq_val Q.toGenerators hπ hXQ).isQuotientMap
    ker_π := tateSeries.ker_eq_closure_span_relation Q hπ hXQ
    mem_plus_iff := Pair.mem_finiteAlgebra_plus_iff_tateSeriesPlus Aplus fun _ hf ↦
      tateSeriesPair.evalAlgHom_mem_plus z hz q hf
    exists_unit_π_jacobian := ⟨u, hu, by rw [map_pow, mul_comm]; exact hk⟩ }⟩

end StandardEtalePresentation

end TauCeti.Huber
