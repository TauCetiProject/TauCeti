/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Order
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.Grassmannian.Basic

/-!
# Points of the Grassmannian are Zariski-local

Let `M` be a module over a commutative ring `R`, and `A` a commutative `R`-algebra. This file
proves that the points of the Grassmannian functor `A ↦ G(k, A ⊗[R] M; A)` glue uniquely along
a standard Zariski cover of `Spec A`: for elements `s ⊆ A` generating the unit ideal, a point
`N ∈ G(k, A ⊗[R] M; A)` is determined by its base changes to the localizations `A[1/r]`,
`r ∈ s`, and a family of points over the `A[1/r]` whose base changes to the overlaps
`A[1/r] ⊗[A] A[1/r']` agree comes from a point over `A`. This is the sheaf property of
the Grassmannian functor for standard Zariski covers, the input needed to identify the points of
the glued Grassmannian scheme with the points of the functor.

The gluing of kernels and finite projective quotients is also provided without a constant-rank
assumption. In particular, quotients of different ranks on disjoint clopen pieces assemble into
a finite projective quotient on the entire spectrum. The same construction applies to arbitrary
standard Zariski covers, provided the kernels agree on the overlaps.

The tool is a description of base change along a localization. If `B` is the localization of
`A` at a submonoid `S`, then the image of `x ∈ A ⊗[R] M` lies in the base change of `N` to `B`
exactly when `t • x ∈ N` for some `t ∈ S` (`Module.Grassmannian.rTensor_mem_map_iff`). The glued
point is the submodule of the `x` whose images in each `A[1/r] ⊗[R] M` lie in the given point. Its
quotient is finite projective of rank `k` because its base change to each `A[1/r]` is, by the
local–global principles for finite presentation and flatness.

## Main results

* `Module.Grassmannian.glueSubmodule`: the submodule specified by local membership conditions.
* `Module.Grassmannian.ker_baseChangeMkQ_glueSubmodule`: its prescribed localized kernels.
* `Module.Grassmannian.eq_glueSubmodule_iff`: the uniqueness characterization.
* `Module.Grassmannian.finite_projective_quotient_glueSubmodule`: local finite projective
  quotients glue without a constant-rank assumption.
* `Module.Grassmannian.rTensor_mem_map_iff`: membership in the base change of a point along a
  localization.
* `Module.Grassmannian.eq_of_isLocalized_span`: a point of `G(k, A ⊗[R] M; A)` is determined by
  its base changes to the localizations `A[1/r]` for `r` in a set generating the unit ideal.
* `Module.Grassmannian.exists_map_eq_of_isLocalized_span`: points over the localizations `A[1/r]`
  at a set generating the unit ideal, compatible on the overlaps `A[1/r] ⊗[A] A[1/r']`,
  glue to a point over `A`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

universe u v w

open TensorProduct

namespace Module.Grassmannian

section Semiring

variable {R : Type u} [CommSemiring R] {M : Type v} [AddCommMonoid M] [Module R M]
  {A : Type w} [CommSemiring A] [Algebra R A] {s : Set A}
  {B : s → Type w} [∀ r, CommSemiring (B r)] [∀ r, Algebra R (B r)] [∀ r, Algebra A (B r)]
  [∀ r, IsScalarTower R A (B r)] (N : ∀ r : s, Submodule (B r) (B r ⊗[R] M))

/-- The vectors of `A ⊗[R] M` whose image in every `B r ⊗[R] M` lies in `N r`. -/
def glueSubmodule : Submodule A (A ⊗[R] M) :=
  ⨅ r : s, ((N r).restrictScalars A).comap
    (AlgebraTensorModule.rTensor R M (Algebra.linearMap A (B r)))

@[simp]
theorem mem_glueSubmodule {x : A ⊗[R] M} :
    x ∈ glueSubmodule N ↔
      ∀ r : s, (IsScalarTower.toAlgHom R A (B r)).toLinearMap.rTensor M x ∈ N r := by
  simp only [glueSubmodule, Submodule.mem_iInf, Submodule.mem_comap,
    Submodule.restrictScalars_mem, AlgebraTensorModule.rTensor_linearMap_apply]

end Semiring

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

section BaseChange

variable {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [Algebra A B]
  [IsScalarTower R A B] (S : Submonoid A) [IsLocalization S B]

/-- Let `B` be the localization of `A` at `S`. The image of `x ∈ A ⊗[R] M` in `B ⊗[R] M` lies in
the kernel of `baseChangeMkQ B N` exactly when `t • x ∈ N` for some `t ∈ S`. -/
theorem rTensor_mem_ker_baseChangeMkQ_iff (N : Submodule A (A ⊗[R] M)) (x : A ⊗[R] M) :
    (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x ∈
        LinearMap.ker (baseChangeMkQ B N) ↔ ∃ t ∈ S, t • x ∈ N := by
  rw [LinearMap.mem_ker, baseChangeMkQ_rTensor,
    ← TensorProduct.mk_apply, IsLocalizedModule.eq_zero_iff S]
  simp [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

/-- **Base change along a localization.** Let `B` be the localization of `A` at `S` and
`N ∈ G(k, A ⊗[R] M; A)`. The image of `x ∈ A ⊗[R] M` lies in the base change of `N` to `B`
exactly when `t • x ∈ N` for some `t ∈ S`. -/
theorem rTensor_mem_map_iff (N : G(k, A ⊗[R] M; A)) (x : A ⊗[R] M) :
    (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x ∈
        (map (IsScalarTower.toAlgHom R A B) N).toSubmodule ↔ ∃ t ∈ S, t • x ∈ N.toSubmodule := by
  rw [map_toAlgHom_toSubmodule, rTensor_mem_ker_baseChangeMkQ_iff S]

end BaseChange

section Local

variable {A : Type w} [CommRing A] [Algebra R A] (s : Set A)
  {B : s → Type w} [∀ r, CommRing (B r)] [∀ r, Algebra R (B r)] [∀ r, Algebra A (B r)]
  [∀ r, IsScalarTower R A (B r)] [∀ r : s, IsLocalization.Away r.val (B r)]

/-- A submodule is determined by its native base-change kernels on a standard Zariski cover.
No condition on its quotient is required. -/
theorem eq_of_ker_baseChangeMkQ_eq (hs : Ideal.span s = ⊤)
    {N N' : Submodule A (A ⊗[R] M)}
    (h : ∀ r : s, (baseChangeMkQ (B r) N).ker = (baseChangeMkQ (B r) N').ker) : N = N' := by
  suffices H : ∀ {N N' : Submodule A (A ⊗[R] M)},
      (∀ r : s, (baseChangeMkQ (B r) N).ker = (baseChangeMkQ (B r) N').ker) → N ≤ N' from
    le_antisymm (H h) (H fun r ↦ (h r).symm)
  intro N N' h x hx
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hs x fun r ↦ ?_
  have hx' : (IsScalarTower.toAlgHom R A (B r)).toLinearMap.rTensor M x ∈
      (baseChangeMkQ (B r) N).ker := by
    rw [ker_baseChangeMkQ]
    exact Submodule.subset_span (Set.mem_image_of_mem _ hx)
  rw [h r, rTensor_mem_ker_baseChangeMkQ_iff (.powers r.val)] at hx'
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hx'
  exact ⟨n, hn⟩

/-- Points of a fixed-rank Grassmannian are determined on a standard Zariski cover. -/
theorem eq_of_isLocalized_span (hs : Ideal.span s = ⊤) {N N' : G(k, A ⊗[R] M; A)}
    (h : ∀ r : s, map (IsScalarTower.toAlgHom R A (B r)) N =
      map (IsScalarTower.toAlgHom R A (B r)) N') : N = N' := by
  apply Grassmannian.ext
  apply eq_of_ker_baseChangeMkQ_eq s hs (B := B)
  intro r
  simpa only [map_toAlgHom_toSubmodule] using congrArg Grassmannian.toSubmodule (h r)

end Local

section Glue

/-! Throughout, the image of `x ∈ A ⊗[R] M` in `B r ⊗[R] M` is written as the base change
`(IsScalarTower.toAlgHom R A (B r)).toLinearMap.rTensor M x` of the structure map. As a function
this is the `A`-linear map `AlgebraTensorModule.rTensor R M (Algebra.linearMap A (B r))`
(`TensorProduct.AlgebraTensorModule.rTensor_linearMap_apply`), which is how its `A`-linearity is
used. -/

variable {A : Type w} [CommRing A] [Algebra R A] {s : Set A}
  {B : s → Type w} [∀ r, CommRing (B r)] [∀ r, Algebra R (B r)] [∀ r, Algebra A (B r)]
  [∀ r, IsScalarTower R A (B r)] (N : ∀ r : s, Submodule (B r) (B r ⊗[R] M))

variable [∀ r : s, IsLocalization.Away r.val (B r)]

/-- Under the compatibility hypothesis, if the image of `x` in `B r ⊗[R] M` lies in `N r`, then
for every `r'` some power of `r` moves the image of `x` in `B r' ⊗[R] M` into `N r'`. -/
private theorem exists_pow_smul_rTensor_mem
    (hN : ∀ r r' : s, Submodule.span (B r ⊗[A] B r')
        ((Algebra.TensorProduct.includeLeft :
          B r →ₐ[R] B r ⊗[A] B r').toLinearMap.rTensor M '' N r) =
      Submodule.span (B r ⊗[A] B r')
        (((Algebra.TensorProduct.includeRight :
          B r' →ₐ[A] B r ⊗[A] B r').restrictScalars R).toLinearMap.rTensor M '' N r'))
    {r : s} {x : A ⊗[R] M}
    (hx : (IsScalarTower.toAlgHom R A (B r)).toLinearMap.rTensor M x ∈ N r)
    (r' : s) : ∃ n : ℕ, (IsScalarTower.toAlgHom R A (B r')).toLinearMap.rTensor M
      (r.val ^ n • x) ∈ N r' := by
  have hx' := Submodule.subset_span (R := B r' ⊗[A] B r) (Set.mem_image_of_mem
    (((Algebra.TensorProduct.includeRight :
      B r →ₐ[A] B r' ⊗[A] B r).restrictScalars R).toLinearMap.rTensor M) hx)
  -- on the overlap `B r' ⊗[A] B r`, the two images of `x` agree
  have hover : ((Algebra.TensorProduct.includeRight : B r →ₐ[A] B r' ⊗[A] B r).restrictScalars
        R).toLinearMap.rTensor M ((IsScalarTower.toAlgHom R A (B r)).toLinearMap.rTensor M x) =
      (Algebra.TensorProduct.includeLeft : B r' →ₐ[R] B r' ⊗[A] B r).toLinearMap.rTensor M
        ((IsScalarTower.toAlgHom R A (B r')).toLinearMap.rTensor M x) := by
    rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
    congr 2
    ext a
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  -- `includeLeft` is the structure map of the `B r'`-algebra `B r' ⊗[A] B r`, so the base change
  -- along it is described by `rTensor_mem_map_iff` for the localization of `B r'` at `r`
  have hincl : (Algebra.TensorProduct.includeLeft : B r' →ₐ[R] B r' ⊗[A] B r) =
      IsScalarTower.toAlgHom R (B r') (B r' ⊗[A] B r) :=
    AlgHom.ext fun _ ↦ by simp
  rw [hover, ← hN r' r, hincl,
    ← ker_baseChangeMkQ, SetLike.mem_coe,
    rTensor_mem_ker_baseChangeMkQ_iff (Algebra.algebraMapSubmonoid (B r') (.powers r.val))] at hx'
  obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hn⟩ := hx'
  refine ⟨n, ?_⟩
  rwa [AlgHom.rTensor_toLinearMap_apply_smul, IsScalarTower.toAlgHom_apply]

/-- Under the compatibility hypothesis, the image of `x` in `B r ⊗[R] M` lies in `N r` exactly
when some power of `r` moves `x` into `glueSubmodule N`. -/
private theorem rTensor_mem_iff_exists_pow_smul_mem (hs : Ideal.span s = ⊤)
    (hN : ∀ r r' : s, Submodule.span (B r ⊗[A] B r')
        ((Algebra.TensorProduct.includeLeft :
          B r →ₐ[R] B r ⊗[A] B r').toLinearMap.rTensor M '' N r) =
      Submodule.span (B r ⊗[A] B r')
        (((Algebra.TensorProduct.includeRight :
          B r' →ₐ[A] B r ⊗[A] B r').restrictScalars R).toLinearMap.rTensor M '' N r'))
    (r : s) (x : A ⊗[R] M) :
    (IsScalarTower.toAlgHom R A (B r)).toLinearMap.rTensor M x ∈ N r ↔
      ∃ n : ℕ, r.val ^ n • x ∈ glueSubmodule N := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · -- a single power of `r` works for every `r'` in a finite subcover `t ⊆ s`
    obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
    choose n hn using fun r' : t ↦
      exists_pow_smul_rTensor_mem N hN hx ⟨r'.val, hts r'.property⟩
    obtain ⟨n₀, hn₀⟩ := Finite.exists_le n
    refine ⟨n₀, (mem_glueSubmodule N).mpr fun r'' ↦ ?_⟩
    -- and then for every `r'' ∈ s`, since the `r' ∈ t` generate the unit ideal
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem
      (((N r'').restrictScalars A).comap
        (AlgebraTensorModule.rTensor R M (Algebra.linearMap A (B r'')))) _ ht _ fun r' ↦ ?_
    refine exists_pow_smul_rTensor_mem N hN (r := ⟨r'.val, hts r'.property⟩) ?_ r''
    rw [← Nat.sub_add_cancel (hn₀ r'), pow_add, mul_smul, AlgHom.rTensor_toLinearMap_apply_smul]
    exact Submodule.smul_mem _ _ (hn r')
  · have := (mem_glueSubmodule N).mp hn r
    rw [AlgHom.rTensor_toLinearMap_apply_smul, IsScalarTower.toAlgHom_apply,
      algebraMap_smul] at this
    exact (IsLocalization.smul_mem_iff (S := .powers r.val) (s := ⟨r.val ^ n, n, rfl⟩)).mp this

/-- Under the compatibility hypothesis, the base change of `glueSubmodule N` to `B r` is `N r`. -/
theorem ker_baseChangeMkQ_glueSubmodule (hs : Ideal.span s = ⊤)
    (hN : ∀ r r' : s, Submodule.span (B r ⊗[A] B r')
        ((Algebra.TensorProduct.includeLeft :
          B r →ₐ[R] B r ⊗[A] B r').toLinearMap.rTensor M '' N r) =
      Submodule.span (B r ⊗[A] B r')
        (((Algebra.TensorProduct.includeRight :
          B r' →ₐ[A] B r ⊗[A] B r').restrictScalars R).toLinearMap.rTensor M '' N r'))
    (r : s) : LinearMap.ker (baseChangeMkQ (B r) (glueSubmodule N)) = N r := by
  let g := AlgebraTensorModule.rTensor R M (Algebra.linearMap A (B r))
  ext z
  -- write `z = g x / t`; membership of `z` in a `B r`-submodule is membership of `g x`
  obtain ⟨⟨x, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (.powers r.val) g z
  rw [Function.uncurry_apply_pair, IsLocalizedModule.mk'_mem_iff, IsLocalizedModule.mk'_mem_iff,
    AlgebraTensorModule.rTensor_linearMap_apply,
    rTensor_mem_ker_baseChangeMkQ_iff (.powers r.val), rTensor_mem_iff_exists_pow_smul_mem N hs hN]
  simp only [Submonoid.mem_powers_iff, exists_exists_eq_and]

/-- A submodule is the glued submodule exactly when all its localized kernels are the
prescribed ones. -/
theorem eq_glueSubmodule_iff (hs : Ideal.span s = ⊤)
    (hN : ∀ r r' : s, Submodule.span (B r ⊗[A] B r')
        ((Algebra.TensorProduct.includeLeft :
          B r →ₐ[R] B r ⊗[A] B r').toLinearMap.rTensor M '' N r) =
      Submodule.span (B r ⊗[A] B r')
        (((Algebra.TensorProduct.includeRight :
          B r' →ₐ[A] B r ⊗[A] B r').restrictScalars R).toLinearMap.rTensor M '' N r'))
    (K : Submodule A (A ⊗[R] M)) :
    K = glueSubmodule N ↔ ∀ r : s, (baseChangeMkQ (B r) K).ker = N r := by
  refine ⟨fun h r ↦ h ▸ ker_baseChangeMkQ_glueSubmodule N hs hN r, fun h ↦ ?_⟩
  apply eq_of_ker_baseChangeMkQ_eq s hs (B := B)
  intro r
  rw [h r, ker_baseChangeMkQ_glueSubmodule N hs hN r]

/-- Finite projective quotients glue over a standard Zariski cover, even when their ranks
vary from one open set to another. -/
theorem finite_projective_quotient_glueSubmodule (hs : Ideal.span s = ⊤)
    (hN : ∀ r r' : s, Submodule.span (B r ⊗[A] B r')
        ((Algebra.TensorProduct.includeLeft :
          B r →ₐ[R] B r ⊗[A] B r').toLinearMap.rTensor M '' N r) =
      Submodule.span (B r ⊗[A] B r')
        (((Algebra.TensorProduct.includeRight :
          B r' →ₐ[A] B r ⊗[A] B r').restrictScalars R).toLinearMap.rTensor M '' N r'))
    [∀ r : s, Module.Finite (B r) ((B r ⊗[R] M) ⧸ N r)]
    [∀ r : s, Module.Projective (B r) ((B r ⊗[R] M) ⧸ N r)] :
    Module.Finite A ((A ⊗[R] M) ⧸ glueSubmodule N) ∧
      Module.Projective A ((A ⊗[R] M) ⧸ glueSubmodule N) := by
  let Q := (A ⊗[R] M) ⧸ glueSubmodule N
  let e (r : s) : ((B r ⊗[R] M) ⧸ N r) ≃ₗ[B r] B r ⊗[A] Q :=
    Submodule.quotEquivOfEq _ _ (ker_baseChangeMkQ_glueSubmodule N hs hN r).symm ≪≫ₗ
      baseChangeMkQEquiv (glueSubmodule N)
  have hfin (r : s) : Module.Finite (B r) (B r ⊗[A] Q) := Module.Finite.equiv (e r)
  have hproj (r : s) : Module.Projective (B r) (B r ⊗[A] Q) := Module.Projective.of_equiv (e r)
  have : Module.FinitePresentation A Q :=
    Module.FinitePresentation.of_localizationSpan' s hs (Rₚ := B)
      (fun r ↦ TensorProduct.mk A (B r) Q 1) fun r ↦
        have := hfin r
        have := hproj r
        Module.finitePresentation_of_projective _ _
  have : Module.Flat A Q := by
    refine Module.flat_of_isLocalized_span A Q s hs (fun r ↦ B r ⊗[A] Q)
      (fun r ↦ TensorProduct.mk A (B r) Q 1) fun r ↦ ?_
    have := hproj r
    have : Module.Flat A (B r) := IsLocalization.flat (B r) (.powers r.val)
    exact Module.Flat.trans A (B r) (B r ⊗[A] Q)
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

variable (N : ∀ r : s, G(k, B r ⊗[R] M; B r))

variable (s) in
/-- **Points of the Grassmannian glue along a Zariski cover.** Let `s ⊆ A` generate the unit
ideal, and let `B r` be the localization `A[1/r]` for `r ∈ s`. Given points
`N r ∈ G(k, B r ⊗[R] M; B r)` whose base changes to every overlap `B r ⊗[A] B r'` agree, there is
a point of `G(k, A ⊗[R] M; A)` whose base change to each `B r` is `N r`. By
`Module.Grassmannian.eq_of_isLocalized_span` it is unique. -/
theorem exists_map_eq_of_isLocalized_span (hs : Ideal.span s = ⊤)
    (hN : ∀ r r' : s, map (Algebra.TensorProduct.includeLeft : B r →ₐ[R] B r ⊗[A] B r') (N r) =
      map ((Algebra.TensorProduct.includeRight : B r' →ₐ[A] B r ⊗[A] B r').restrictScalars R)
        (N r')) :
    ∃ N₀ : G(k, A ⊗[R] M; A), ∀ r : s, map (IsScalarTower.toAlgHom R A (B r)) N₀ = N r := by
  have hcompat : ∀ r r' : s, _ := fun r r' ↦
    congrArg Grassmannian.toSubmodule (hN r r')
  simp only [map_toSubmodule_eq_span] at hcompat
  let Q := (A ⊗[R] M) ⧸ glueSubmodule (fun r ↦ (N r).toSubmodule)
  -- the base change of the quotient `Q` to `B r` is the quotient of `B r ⊗[R] M` by `N r`
  let e (r : s) : ((B r ⊗[R] M) ⧸ (N r).toSubmodule) ≃ₗ[B r] B r ⊗[A] Q :=
    Submodule.quotEquivOfEq _ _
      (ker_baseChangeMkQ_glueSubmodule (fun r ↦ (N r).toSubmodule) hs hcompat r).symm ≪≫ₗ
      baseChangeMkQEquiv (glueSubmodule (fun r ↦ (N r).toSubmodule))
  obtain ⟨hfin, hproj⟩ := finite_projective_quotient_glueSubmodule
    (fun r ↦ (N r).toSubmodule) hs hcompat
  let := hfin
  let := hproj
  refine ⟨{ toSubmodule := glueSubmodule (fun r ↦ (N r).toSubmodule)
            finite_quotient := inferInstance
            projective_quotient := inferInstance
            rankAtStalk_eq := fun p ↦ ?_ }, fun r ↦ ?_⟩
  · -- the rank of `Q` at `p` is read off a localization `B r` with `r ∉ p`
    obtain ⟨r, hr⟩ : ∃ r : s, r.val ∉ p.asIdeal := by
      by_contra! h
      exact p.isPrime.ne_top (eq_top_iff.mpr (hs ▸ Ideal.span_le.mpr fun x hx ↦ h ⟨x, hx⟩))
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (B r))) := by
      rw [PrimeSpectrum.localization_away_comap_range (B r) r.val]
      exact hr
    rw [← rankAtStalk_baseChange, ← rankAtStalk_eq_of_equiv (e r)]
    exact (N r).rankAtStalk_eq q
  · ext : 1
    rw [map_toAlgHom_toSubmodule]
    exact ker_baseChangeMkQ_glueSubmodule (fun r ↦ (N r).toSubmodule) hs hcompat r

end Glue

end Module.Grassmannian
