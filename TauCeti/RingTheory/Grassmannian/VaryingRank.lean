/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.StableLocus
public import TauCeti.RingTheory.Grassmannian.Localization
public import TauCeti.RingTheory.Spectrum.Prime.Rank.Fiber

import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.BaseChange

/-!
# Quotient Grassmannian points on the clopen rank factors

For a submodule with finite projective quotient, the clopen rank fibres cut out coefficient
rings over which scalar extension gives native constant-rank Grassmannian points. Stability
under an endomorphism is preserved.

These points supply the affine pieces of the classifying morphism to the finite coproduct of
stable Grassmannians, including for nonreduced coefficient algebras. Conversely, compatible stable
kernels with finite projective quotients on a standard Zariski cover glue uniquely, without
requiring a common quotient rank. In particular, stable kernels on the clopen fibres of any
locally constant function glue uniquely, even when some fibres are empty
(`Module.Grassmannian.existsUnique_stable_quotient_of_fiberRing`).

Base change of a kernel with finite projective quotient of varying rank keeps the quotient
finite projective, with the pulled-back stalk ranks, and base change kernels are transitive
along towers of coefficient algebras.

## References

* The Stacks Project, Tags 00EE and 089R, for clopen decompositions and quotient Grassmannians.
-/

public section

universe u v w

open TensorProduct PrimeSpectrum Module.Grassmannian
open scoped Module.Grassmannian

attribute [local instance] Module.finitePresentation_of_projective

namespace Submodule

variable {R : Type u} {M : Type v} {A : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A] [Algebra R A]

section RankPoints

variable (N : Submodule A (A ⊗[R] M)) [Module.Finite A ((A ⊗[R] M) ⧸ N)]
  [Module.Projective A ((A ⊗[R] M) ⧸ N)]

/-- The fixed-rank quotient on the canonical rank-`r` factor. Its kernel is the scalar
extension of `N`, defined using the native quotient map `baseChangeMkQ`. -/
noncomputable def quotientRankPoint (r : ℕ) :
    G(r, Module.rankRing A ((A ⊗[R] M) ⧸ N) r ⊗[R] M; Module.rankRing A ((A ⊗[R] M) ⧸ N) r) :=
  ofSurjective (baseChangeMkQ (Module.rankRing A ((A ⊗[R] M) ⧸ N) r) N)
    (baseChangeMkQ_surjective N) (Module.rankAtStalk_rankRing_tensorProduct A ((A ⊗[R] M) ⧸ N) r)

/-- The kernel on a rank factor is the kernel of the scalar-extended quotient map. -/
@[simp]
theorem quotientRankPoint_toSubmodule (r : ℕ) :
    (quotientRankPoint N r).toSubmodule =
      (baseChangeMkQ (Module.rankRing A ((A ⊗[R] M) ⧸ N) r) N).ker :=
  toSubmodule_ofSurjective _ _ _

/-- A stable kernel remains stable on each of its quotient-rank factors. -/
theorem quotientRankPoint_mem_invtSubmodule {t : Module.End R M}
    (hN : N ∈ Module.End.invtSubmodule (t.baseChange A)) (r : ℕ) :
    (quotientRankPoint N r).toSubmodule ∈
      Module.End.invtSubmodule (t.baseChange (Module.rankRing A ((A ⊗[R] M) ⧸ N) r)) := by
  rw [quotientRankPoint_toSubmodule]
  exact ker_baseChangeMkQ_mem_invtSubmodule hN

end RankPoints

end Submodule

namespace Module.Grassmannian

section Glue

variable {R : Type u} {M : Type v} {A : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A] [Algebra R A] {s : Set A}
  {B : s → Type w} [∀ r, CommRing (B r)] [∀ r, Algebra R (B r)] [∀ r, Algebra A (B r)]
  [∀ r, IsScalarTower R A (B r)] (N : ∀ r : s, Submodule (B r) (B r ⊗[R] M))

variable [∀ r : s, IsLocalization.Away r.val (B r)]
  [∀ r : s, Module.Finite (B r) ((B r ⊗[R] M) ⧸ N r)]
  [∀ r : s, Module.Projective (B r) ((B r ⊗[R] M) ⧸ N r)]

/-- Compatible stable kernels with finite projective quotients glue uniquely over a standard
Zariski cover. Quotient ranks may vary, and the test algebra may be nonreduced. -/
theorem existsUnique_stable_quotient_of_isLocalized_span (hs : Ideal.span s = ⊤)
    (hN : GlueCompatible N)
    {t : Module.End R M} (hst : ∀ r : s, N r ∈ Module.End.invtSubmodule (t.baseChange (B r))) :
    ∃! K : Submodule A (A ⊗[R] M),
      Module.Finite A ((A ⊗[R] M) ⧸ K) ∧ Module.Projective A ((A ⊗[R] M) ⧸ K) ∧
        K ∈ Module.End.invtSubmodule (t.baseChange A) ∧
          ∀ r : s, (baseChangeMkQ (B r) K).ker = N r := by
  obtain ⟨hfin, hproj⟩ := finite_projective_quotient_glueSubmodule N hs hN
  refine ⟨glueSubmodule N,
    ⟨hfin, hproj, glueSubmodule_mem_invtSubmodule N hst,
      ker_baseChangeMkQ_glueSubmodule N hs hN⟩, ?_⟩
  intro K hK
  exact (eq_glueSubmodule_iff N hs hN K).mpr hK.2.2.2

end Glue

section BaseChange

variable {R : Type u} {M : Type v} {A B C : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A] [Algebra R A] [CommRing B] [CommRing C] [Algebra R B] [Algebra A B]
  [IsScalarTower R A B] (N : Submodule A (A ⊗[R] M))

/-- The base change of a kernel to the coefficient ring itself is the kernel. -/
@[simp]
theorem ker_baseChangeMkQ_self : (baseChangeMkQ A N).ker = N := by
  have h : (IsScalarTower.toAlgHom R A A).toLinearMap = LinearMap.id := LinearMap.ext fun _ ↦ rfl
  rw [ker_baseChangeMkQ, h, LinearMap.rTensor_id, LinearMap.id_coe, Set.image_id,
    Submodule.span_eq]

/-- The scalar extension of a finite quotient is finite. -/
instance finite_quotient_ker_baseChangeMkQ [Module.Finite A ((A ⊗[R] M) ⧸ N)] :
    Module.Finite B ((B ⊗[R] M) ⧸ (baseChangeMkQ B N).ker) :=
  Module.Finite.equiv
    ((baseChangeMkQ B N).quotKerEquivOfSurjective (baseChangeMkQ_surjective N)).symm

/-- The scalar extension of a projective quotient is projective. -/
instance projective_quotient_ker_baseChangeMkQ [Module.Projective A ((A ⊗[R] M) ⧸ N)] :
    Module.Projective B ((B ⊗[R] M) ⧸ (baseChangeMkQ B N).ker) :=
  Module.Projective.of_equiv
    ((baseChangeMkQ B N).quotKerEquivOfSurjective (baseChangeMkQ_surjective N)).symm

/-- The stalk ranks of a scalar-extended finite flat quotient are those of the original
quotient at the image primes. -/
theorem rankAtStalk_quotient_ker_baseChangeMkQ [Module.Finite A ((A ⊗[R] M) ⧸ N)]
    [Module.Flat A ((A ⊗[R] M) ⧸ N)] (q : PrimeSpectrum B) :
    rankAtStalk ((B ⊗[R] M) ⧸ (baseChangeMkQ B N).ker) q =
      rankAtStalk ((A ⊗[R] M) ⧸ N) (q.comap (algebraMap A B)) := by
  rw [rankAtStalk_eq_of_equiv
    ((baseChangeMkQ B N).quotKerEquivOfSurjective (baseChangeMkQ_surjective N)),
    rankAtStalk_baseChange]

/-- The base change of the kernel over `B` along an `A`-algebra map `χ : B → C` spans the
kernel over `C`. -/
theorem span_rTensor_image_ker_baseChangeMkQ [Algebra R C] [Algebra A C] [IsScalarTower R A C]
    (χ : B →ₐ[A] C) :
    Submodule.span C
        ((χ.restrictScalars R).toLinearMap.rTensor M '' (baseChangeMkQ B N).ker) =
      (baseChangeMkQ C N).ker := by
  rw [ker_baseChangeMkQ, ker_baseChangeMkQ, Submodule.span_rTensor_image_span, Set.image_image]
  have h : (χ.restrictScalars R).toLinearMap ∘ₗ (IsScalarTower.toAlgHom R A B).toLinearMap =
      (IsScalarTower.toAlgHom R A C).toLinearMap :=
    LinearMap.ext fun a ↦ χ.commutes a
  refine congrArg (Submodule.span C) (Set.image_congr fun x _ ↦ ?_)
  rw [← LinearMap.rTensor_comp_apply, h]

/-- Base change kernels are transitive along a tower `A → B → C`. -/
theorem ker_baseChangeMkQ_ker_baseChangeMkQ [Algebra R C] [Algebra A C] [IsScalarTower R A C]
    [Algebra B C] [IsScalarTower R B C] [IsScalarTower A B C] :
    (baseChangeMkQ C (baseChangeMkQ B N).ker).ker = (baseChangeMkQ C N).ker := by
  rw [ker_baseChangeMkQ (B := C) (baseChangeMkQ B N).ker]
  exact span_rTensor_image_ker_baseChangeMkQ N (IsScalarTower.toAlgHom A B C)

end BaseChange

section FiberRing

open LocallyConstant

variable {R : Type u} {M : Type v} {A : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A] [Algebra R A] {ι : Type*} (f : LocallyConstant (PrimeSpectrum A) ι)
  (N : ∀ i, Submodule (f.fiberRing i) (f.fiberRing i ⊗[R] M))

/-- Indexed by their idempotents through a choice of labels, kernels on the fibre rings are
compatible on the overlaps: the overlap of a fibre ring with itself is that ring, and distinct
fibres do not overlap. -/
private theorem glueCompatible_fiberRing
    {σ : Set.range (fiberIdempotent f.isLocallyConstant) → ι}
    (hσ : ∀ y, fiberIdempotent f.isLocallyConstant (σ y) = y.val) :
    GlueCompatible (B := fun y ↦ f.fiberRing (σ y)) fun y ↦ N (σ y) := by
  refine (glueCompatible_iff _).2 fun y y' ↦ ?_
  by_cases hyy : y = y'
  · -- a quotient of `A` has a single structure map into its tensor square
    subst hyy
    have hinc : (Algebra.TensorProduct.includeLeft :
          f.fiberRing (σ y) →ₐ[R] f.fiberRing (σ y) ⊗[A] f.fiberRing (σ y)) =
        (Algebra.TensorProduct.includeRight :
          f.fiberRing (σ y) →ₐ[A] f.fiberRing (σ y) ⊗[A] f.fiberRing (σ y)).restrictScalars
          R := by
      refine AlgHom.ext fun b ↦ ?_
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp only [Algebra.TensorProduct.includeLeft_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, ← Ideal.Quotient.algebraMap_eq,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [hinc]
  · -- distinct fibres are disjoint, so their tensor product vanishes
    have := f.subsingleton_fiberRing_tensorProduct fun h ↦
      hyy (Subtype.ext ((hσ y).symm.trans ((congrArg _ h).trans (hσ y'))))
    exact Subsingleton.elim _ _

/-- **Stable quotients glue along a clopen decomposition.** Let `f` be a locally constant
function on `Spec A`. Stable kernels with finite projective quotients on its fibre rings glue
uniquely to a stable kernel with finite projective quotient over `A`. The quotient ranks may
differ between fibres, empty fibres are allowed, and `A` may be nonreduced. -/
theorem existsUnique_stable_quotient_of_fiberRing
    [∀ i, Module.Finite (f.fiberRing i) ((f.fiberRing i ⊗[R] M) ⧸ N i)]
    [∀ i, Module.Projective (f.fiberRing i) ((f.fiberRing i ⊗[R] M) ⧸ N i)]
    {t : Module.End R M}
    (hst : ∀ i, N i ∈ Module.End.invtSubmodule (t.baseChange (f.fiberRing i))) :
    ∃! K : Submodule A (A ⊗[R] M),
      Module.Finite A ((A ⊗[R] M) ⧸ K) ∧ Module.Projective A ((A ⊗[R] M) ⧸ K) ∧
        K ∈ Module.End.invtSubmodule (t.baseChange A) ∧
          ∀ i, (baseChangeMkQ (f.fiberRing i) K).ker = N i := by
  let e i := fiberIdempotent f.isLocallyConstant i
  -- Index the fibres by the set of their idempotents, choosing a label for each idempotent.
  -- Labels with empty fibres share the idempotent `0`.
  choose σ hσ using fun y : Set.range e ↦ y.property
  have (y : Set.range e) : IsLocalization.Away y.val (f.fiberRing (σ y)) := by
    rw [← hσ y]
    infer_instance
  obtain ⟨K, ⟨hfin, hproj, hK, hker⟩, huniq⟩ :=
    existsUnique_stable_quotient_of_isLocalized_span (B := fun y ↦ f.fiberRing (σ y))
      (fun y ↦ N (σ y)) (span_range_fiberIdempotent f.isLocallyConstant)
      (glueCompatible_fiberRing f N hσ) fun y ↦ hst (σ y)
  refine ⟨K, ⟨hfin, hproj, hK, fun i ↦ ?_⟩,
    fun K' hK' ↦ huniq K' ⟨hK'.1, hK'.2.1, hK'.2.2.1, fun y ↦ hK'.2.2.2 (σ y)⟩⟩
  have key (j : ι) (hj : σ ⟨e i, i, rfl⟩ = j) : (baseChangeMkQ (f.fiberRing j) K).ker = N j := by
    subst hj
    exact hker _
  by_cases hi : σ ⟨e i, i, rfl⟩ = i
  · exact key i hi
  · -- otherwise the fibre over `i` is empty, so its fibre ring is zero
    have h0 : e i = 0 := by
      have hσi : e (σ ⟨e i, i, rfl⟩) = e i := hσ _
      calc e i = e i * e i := (isIdempotentElem_fiberIdempotent f.isLocallyConstant i).eq.symm
        _ = e (σ ⟨e i, i, rfl⟩) * e i := by rw [hσi]
        _ = 0 := fiberIdempotent_mul_fiberIdempotent_of_ne _ hi
    have : Subsingleton (f.fiberRing i) := by
      rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]
      simp only [e] at h0
      simp [h0]
    exact Subsingleton.elim _ _

end FiberRing

end Module.Grassmannian
