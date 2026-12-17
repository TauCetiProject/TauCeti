/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Basic

import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# Extension of scalars of a quotient Grassmannian point

A quotient Grassmannian point over `R` extends to every commutative `R`-algebra. Its kernel
is the extension of scalars of the original kernel. This uses the existing Grassmannian
functor through the base change of the quotient map.

The same holds for kernels of varying rank: base change of a kernel with finite projective
quotient keeps the quotient finite projective, with the pulled-back stalk ranks, and base change
kernels are transitive along towers of coefficient algebras.
-/

public section

universe u v w

open TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Extension of scalars of a quotient Grassmannian point. -/
noncomputable def baseChange (P : G(k, M; R)) (A : Type w) [CommRing A] [Algebra R A] :
    G(k, A ⊗[R] M; A) :=
  ofSurjective (P.toSubmodule.mkQ.baseChange A)
    (P.toSubmodule.mkQ.baseChange_surjective A P.toSubmodule.mkQ_surjective)
    (fun p ↦ (Module.rankAtStalk_baseChange p).trans (P.rankAtStalk_eq _))

/-- The kernel of an extended quotient is the extension of scalars of the original kernel. -/
@[simp]
theorem toSubmodule_baseChange (P : G(k, M; R)) :
    (P.baseChange A).toSubmodule = P.toSubmodule.baseChange A := by
  rw [baseChange, toSubmodule_ofSurjective,
    LinearMap.ker_baseChange_of_surjective A _ P.toSubmodule.mkQ_surjective,
    Submodule.ker_mkQ]

variable (B) [Algebra A B] [IsScalarTower R A B] in
/-- Over a tower `R → A → B`, extending scalars from `A` to `B` agrees with the
Grassmannian map along `A → B` after identifying `B ⊗[A] (A ⊗[R] M)` with `B ⊗[R] M`. -/
theorem baseChangeEquiv_baseChange (U : G(k, A ⊗[R] M; A)) :
    baseChangeEquiv A (U.baseChange B) = map (IsScalarTower.toAlgHom R A B) U := by
  ext : 1
  simp [map_toAlgHom_toSubmodule, ker_baseChangeMkQ_eq_map,
    LinearMap.ker_baseChange_of_surjective B _ U.toSubmodule.mkQ_surjective]

/-- Extending a point from the ground ring is natural in the coefficient algebra. -/
@[simp]
theorem map_baseChange (f : A →ₐ[R] B) (P : G(k, M; R)) :
    map f (P.baseChange A) = P.baseChange B := by
  ext : 1
  rw [map_toSubmodule_eq_span, toSubmodule_baseChange, toSubmodule_baseChange,
    Submodule.baseChange_eq_span, Submodule.span_rTensor_image_span,
    Submodule.baseChange_eq_span]
  simp only [Submodule.map_coe, Set.image_image]
  congr 1
  exact Set.image_congr fun x _ ↦ by simp

/-- Extending scalars from `R` to itself and identifying `R ⊗[R] M` with `M` recovers
the original quotient Grassmannian point. -/
@[simp]
theorem grassmannianCongr_lid_baseChange (P : G(k, M; R)) :
    (TensorProduct.lid R M).grassmannianCongr (P.baseChange R) = P := by
  ext : 1
  simp [Submodule.baseChange_eq_span, ← TensorProduct.toLinearMap_symm_lid, ← Submodule.map_comp]

section Kernel

variable {C : Type w} [CommRing C] [Algebra A B] [IsScalarTower R A B]
  (N : Submodule A (A ⊗[R] M))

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

end Kernel

end Module.Grassmannian
