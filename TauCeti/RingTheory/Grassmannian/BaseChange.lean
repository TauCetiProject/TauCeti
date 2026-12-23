/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.RingTheory.Grassmannian.Basic

import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Extension of scalars of a quotient Grassmannian point

A quotient Grassmannian point over `R` extends to every commutative `R`-algebra. Its kernel
is the extension of scalars of the original kernel. This uses the existing Grassmannian
functor through the base change of the quotient map.

The same holds for kernels of varying rank: base change of a kernel with finite projective
quotient keeps the quotient finite projective, with the pulled-back stalk ranks, and base change
kernels are transitive along towers of coefficient algebras.

The extended kernel is spanned by the tensors `1 ⊗ x` (`toSubmodule_baseChange_eq_span`).
Extension of scalars commutes with transport along a linear equivalence
(`grassmannianCongr_baseChange`).

Let `f : M → N` be linear over `R`, and let `V` be a point of `M` over `R` and `V'` a point of
`N` over `A` of the same quotient rank. Suppose the kernel of `V'` contains `f(V)`. If the map
`A ⊗[R] M → N` induced by `f` is surjective, the kernel is the span of `f(V)`
(`toSubmodule_eq_span_of_span_le`). Over any further `A`-algebra `C`, the inverse image of the
extended kernel of `V'` along `C ⊗[R] M → C ⊗[A] N` is the extended kernel of `V`
(`toSubmodule_baseChange_eq_comap_of_span_le`).

If `A ⊗[R] M → N` is bijective, `f` restricts to a base change
`V → V'` (`IsBaseChange.exists_isBaseChange_restrict_of_span_le`). Extending `V'`
to any `A`-algebra `C` and cancelling `f` gives the extension of `V` to `C`
(`IsBaseChange.grassmannianEquiv_baseChange_of_span_le`). For `C = A`, cancelling `f` is
transport along `hf.equiv⁻¹` (`IsBaseChange.grassmannianEquiv_self_baseChange`), and agreement
characterizes the span condition
(`IsBaseChange.grassmannianEquiv_self_baseChange_eq_baseChange_iff`). Applying the inverse
point equivalence to the transported point recovers the extension of `V'` to its own ring
(`IsBaseChange.grassmannianEquiv_symm_grassmannianCongr`).

## Source

The span lemmas, the base-change property of the restriction `V → V'` and the
characterization of the span condition are adapted from `IntervalBaseChange` and
`IntervalNaturality` in Richard Eager's unpublished Lean formalization of Grassmannians.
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

variable (A) in
/-- Transport along a linear equivalence commutes with extension of scalars. -/
theorem grassmannianCongr_baseChange {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') (P : G(k, M; R)) :
    (e.baseChange R A M M').grassmannianCongr (P.baseChange A) =
      (e.grassmannianCongr P).baseChange A := by
  ext : 1
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, LinearEquiv.coe_baseChange,
    toSubmodule_baseChange, toSubmodule_baseChange,
    LinearEquiv.toSubmodule_grassmannianCongr_apply, Submodule.baseChange_map]

section Span

variable (A) in
/-- The kernel of an extended point is spanned by the tensors `1 ⊗ₜ x` with `x` in the
original kernel. -/
theorem toSubmodule_baseChange_eq_span (P : G(k, M; R)) :
    (P.baseChange A).toSubmodule =
      Submodule.span A (TensorProduct.mk R A M 1 '' P.toSubmodule) := by
  rw [toSubmodule_baseChange, Submodule.baseChange_eq_span, Submodule.map_coe]

variable {N : Type*} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  {f : M →ₗ[R] N}

/-- If `A ⊗[R] M → N` is surjective and `f(V) ⊆ V'` for kernels of the same corank,
then over any further `A`-algebra `C` the extension of `V` is the inverse image of the
extension of `V'` along the map `C ⊗[R] M → C ⊗[A] N` sending `c ⊗ x` to `c ⊗ f x`. -/
theorem toSubmodule_baseChange_eq_comap_of_span_le (hf : Function.Surjective (f.liftBaseChange A))
    {V : G(k, M; R)} {V' : G(k, N; A)}
    (h : Submodule.span A (f '' V.toSubmodule) ≤ V'.toSubmodule) (C : Type*) [CommRing C]
    [Algebra A C] [Algebra R C] [IsScalarTower R A C] :
    (V.baseChange C).toSubmodule = (V'.baseChange C).toSubmodule.comap
      ((f.liftBaseChange A).baseChange C ∘ₗ
        (AlgebraTensorModule.cancelBaseChange R A C C M).symm.toLinearMap) := by
  -- Pulling back the quotient along this surjection preserves its rank.
  rw [← toSubmodule_comap _ _ (by
    rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
    exact ((f.liftBaseChange A).baseChange_surjective C hf).comp (LinearEquiv.surjective _))]
  apply congrArg toSubmodule
  apply eq_of_le
  rw [toSubmodule_comap, toSubmodule_baseChange, Submodule.baseChange_le_iff_le_comap]
  intro x hx
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearMap.baseChange_tmul,
    LinearMap.liftBaseChange_one_tmul, toSubmodule_baseChange]
  exact Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.span_image_le_iff.mp h x hx)

/-- Suppose the comparison `A ⊗[R] M → N` induced by `f` is surjective. If the kernel of a
point `V'` of `N` over `A` contains the image of the kernel of a point `V` of `M` over `R` of the
same quotient rank, then it is the `A`-span of that image. -/
theorem toSubmodule_eq_span_of_span_le (hf : Function.Surjective (f.liftBaseChange A))
    {V : G(k, M; R)} {V' : G(k, N; A)}
    (h : Submodule.span A (f '' V.toSubmodule) ≤ V'.toSubmodule) :
    V'.toSubmodule = Submodule.span A (f '' V.toSubmodule) := by
  let F := f.liftBaseChange A
  have him : (V.baseChange A).toSubmodule.map F = Submodule.span A (f '' V.toSubmodule) := by
    rw [toSubmodule_baseChange_eq_span, Submodule.map_span, Set.image_image]
    simp only [F, TensorProduct.mk_apply, LinearMap.liftBaseChange_tmul, one_smul]
  -- At C = A the comparison is F followed by the inverse of the unit isomorphism.
  have he := toSubmodule_baseChange_eq_comap_of_span_le hf h A
  rw [AlgebraTensorModule.baseChange_comp_cancelBaseChange_symm_self, Submodule.comap_comp] at he
  rw [← Submodule.map_equiv_eq_comap_symm, ← LinearEquiv.toSubmodule_grassmannianCongr_apply,
    grassmannianCongr_lid_baseChange] at he
  rw [← him, he, Submodule.map_comap_eq_of_surjective hf]

/-- If the kernel of `V'` contains the image of the kernel of `V` under a base change `f`
and the quotient ranks agree, then `f` restricts to a base change of the kernels. -/
theorem _root_.IsBaseChange.exists_isBaseChange_restrict_of_span_le (hf : IsBaseChange A f)
    {V : G(k, M; R)} {V' : G(k, N; A)}
    (hV : Submodule.span A (f '' V.toSubmodule) ≤ V'.toSubmodule) :
    ∃ g : V.toSubmodule →ₗ[R] V'.toSubmodule, (∀ x, (g x : N) = f x) ∧ IsBaseChange A g := by
  have h : ∀ x ∈ V.toSubmodule, f x ∈ V'.toSubmodule.restrictScalars R := by
    simpa only [Submodule.restrictScalars_mem, SetLike.mem_coe] using
      Submodule.span_image_le_iff.1 hV
  let i := (V'.toSubmodule.restrictScalarsEquiv R A N).restrictScalars R
  let g := i.toLinearMap ∘ₗ f.restrict h
  have hg (x : V.toSubmodule) : (g x : N) = f x := by
    simp only [g, i, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply, LinearMap.restrict_apply]
    exact congrArg Subtype.val (Submodule.restrictScalarsEquiv_apply R A N V'.toSubmodule
      ⟨f x, h x x.property⟩)
  refine ⟨g, hg, (IsBaseChange.restrict_iff_injective_and_injOn_and_eq_span hg).2
    ⟨?_, hf.liftBaseChange_injective.injOn,
      toSubmodule_eq_span_of_span_le hf.liftBaseChange_bijective.2 hV⟩⟩
  -- `A ⊗[R] V → A ⊗[R] M` is injective because `M ⧸ V` is projective, hence flat.
  exact LinearMap.lTensor_injective_of_exact_of_flat _ V.toSubmodule.mkQ_surjective _
    V.toSubmodule.injective_subtype (LinearMap.exact_subtype_mkQ _) A

/-- Let `f : M → N` be a base change along `R → A`. Extending a point `V'` of `N` over `A` to `A`
itself and cancelling `f` is transport of `V'` along `hf.equiv⁻¹ : N ≃ A ⊗[R] M`. -/
@[simp]
theorem _root_.IsBaseChange.grassmannianEquiv_self_baseChange (hf : IsBaseChange A f)
    (V' : G(k, N; A)) :
    hf.grassmannianEquiv A (V'.baseChange A) = hf.equiv.symm.grassmannianCongr V' := by
  rw [IsBaseChange.grassmannianEquiv_apply, hf.cancelBaseChange_self,
    LinearEquiv.grassmannianCongr_trans, Equiv.trans_apply, grassmannianCongr_lid_baseChange]

/-- After transport by the inverse comparison, the inverse point equivalence returns the
extension of the original point to its own ring. -/
@[simp]
theorem _root_.IsBaseChange.grassmannianEquiv_symm_grassmannianCongr (hf : IsBaseChange A f)
    (V' : G(k, N; A)) :
    (hf.grassmannianEquiv A).symm (hf.equiv.symm.grassmannianCongr V') = V'.baseChange A := by
  rw [← hf.grassmannianEquiv_self_baseChange, Equiv.symm_apply_apply]

/-- Let `f : M → N` be a base change along `R → A`. A point `V'` of `N` over `A` and a point
`V` of `M` over `R` of the same quotient rank agree after base change to `A` and cancelling `f`
exactly when the kernel of `V'` is spanned by the image of the kernel of `V`. -/
theorem _root_.IsBaseChange.grassmannianEquiv_self_baseChange_eq_baseChange_iff
    (hf : IsBaseChange A f) (V : G(k, M; R)) (V' : G(k, N; A)) :
    hf.grassmannianEquiv A (V'.baseChange A) = V.baseChange A ↔
      V'.toSubmodule = Submodule.span A (f '' V.toSubmodule) := by
  rw [hf.grassmannianEquiv_self_baseChange, Module.Grassmannian.ext_iff,
    LinearEquiv.toSubmodule_grassmannianCongr_apply, toSubmodule_baseChange,
    hf.span_image_eq_map_baseChange]
  exact (Submodule.map_symm_eq_iff hf.equiv).trans eq_comm

/-- Let `f : M → N` be a base change along `R → A`, and let `V` and `V'` be points of `M` over
`R` and of `N` over `A` of the same quotient rank with `f(V) ⊆ V'`. Then for
every `A`-algebra `C`, extending `V'` to `C` and cancelling `f` gives the extension of `V` to
`C`. -/
theorem _root_.IsBaseChange.grassmannianEquiv_baseChange_of_span_le (hf : IsBaseChange A f)
    {V : G(k, M; R)} {V' : G(k, N; A)}
    (hV : Submodule.span A (f '' V.toSubmodule) ≤ V'.toSubmodule) (C : Type*) [CommRing C]
    [Algebra A C] [Algebra R C] [IsScalarTower R A C] :
    hf.grassmannianEquiv C (V'.baseChange C) = V.baseChange C := by
  ext : 1
  rw [IsBaseChange.toSubmodule_grassmannianEquiv, toSubmodule_baseChange, toSubmodule_baseChange,
    toSubmodule_eq_span_of_span_le hf.liftBaseChange_bijective.2 hV]
  exact hf.map_cancelBaseChange_baseChange_span V.toSubmodule C

end Span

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
