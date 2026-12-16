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
`A` at a submonoid `S` and `N` is a submodule of `A ⊗[R] M`, then the image of `x ∈ A ⊗[R] M` lies
in the kernel of `baseChangeMkQ B N`, the base change of `N` to `B`, exactly when `t • x ∈ N` for
some `t ∈ S` (`Module.Grassmannian.rTensor_mem_ker_baseChangeMkQ_iff`). The glued submodule
`Module.Grassmannian.glueSubmodule` consists of the `x` whose images in each `A[1/r] ⊗[R] M` lie in
the given submodule. Its quotient is finite projective when its base change to each `A[1/r]` is, by
the local–global principles for finite presentation and flatness. In the fixed-rank corollary for
points of the Grassmannian, the quotient moreover has rank `k`, since its local ranks are all `k`.

## Main results

* `Module.Grassmannian.glueSubmodule`: the submodule specified by local membership conditions.
* `Module.Grassmannian.glueSubmodule_mem_invtSubmodule`: it is stable under an endomorphism when
  the local submodules are.
* `Module.Grassmannian.GlueCompatible`: compatibility of local submodules on the overlaps, and
  `Module.Grassmannian.glueCompatible_toSubmodule_iff`: its meaning for points of the Grassmannian.
* `Module.Grassmannian.ker_baseChangeMkQ_glueSubmodule`: the prescribed localized kernels of the
  glued submodule.
* `Module.Grassmannian.glueSubmoduleQuotientEquiv`: the base changes of the glued quotient are the
  prescribed local quotients.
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
* `Module.Grassmannian.eq_of_forall_map_evalAlgHom`: a point over a finite product of algebras is
  determined by its base changes to the factors.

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

/-- A family of stable kernels defines a stable glued kernel. This assertion does not require
localization, overlap compatibility, or any condition on the quotients. -/
theorem glueSubmodule_mem_invtSubmodule {t : Module.End R M}
    (hN : ∀ r : s, N r ∈ Module.End.invtSubmodule (t.baseChange (B r))) :
    glueSubmodule N ∈ Module.End.invtSubmodule (t.baseChange A) := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  rw [mem_glueSubmodule] at hx ⊢
  intro r
  rw [LinearMap.rTensor_baseChange]
  exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp (hN r) _ (hx r)

/-- A family of submodules `N r` of `B r ⊗[R] M` is compatible on the overlaps when, for all `r`
and `r'`, the images of `N r` and `N r'` span the same submodule of `(B r ⊗[A] B r') ⊗[R] M`. -/
def GlueCompatible : Prop :=
  ∀ r r' : s, Submodule.span (B r ⊗[A] B r')
      ((Algebra.TensorProduct.includeLeft :
        B r →ₐ[R] B r ⊗[A] B r').toLinearMap.rTensor M '' N r) =
    Submodule.span (B r ⊗[A] B r')
      (((Algebra.TensorProduct.includeRight :
        B r' →ₐ[A] B r ⊗[A] B r').restrictScalars R).toLinearMap.rTensor M '' N r')

/-- Overlap compatibility, stated as equality of the spans of the two images. -/
theorem glueCompatible_iff :
    GlueCompatible N ↔ ∀ r r' : s, Submodule.span (B r ⊗[A] B r')
        ((Algebra.TensorProduct.includeLeft :
          B r →ₐ[R] B r ⊗[A] B r').toLinearMap.rTensor M '' N r) =
      Submodule.span (B r ⊗[A] B r')
        (((Algebra.TensorProduct.includeRight :
          B r' →ₐ[A] B r ⊗[A] B r').restrictScalars R).toLinearMap.rTensor M '' N r') :=
  Iff.rfl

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

/-- For points of the Grassmannian, compatibility of the underlying submodules on the overlaps is
equality of the base changes of the points to the overlaps. -/
theorem glueCompatible_toSubmodule_iff (N : ∀ r : s, G(k, B r ⊗[R] M; B r)) :
    GlueCompatible (fun r ↦ (N r).toSubmodule) ↔
      ∀ r r' : s, map (Algebra.TensorProduct.includeLeft : B r →ₐ[R] B r ⊗[A] B r') (N r) =
        map ((Algebra.TensorProduct.includeRight : B r' →ₐ[A] B r ⊗[A] B r').restrictScalars R)
          (N r') := by
  simp only [glueCompatible_iff, Grassmannian.ext_iff, map_toSubmodule_eq_span]

variable [∀ r : s, IsLocalization.Away r.val (B r)]

/-- Under the compatibility hypothesis, if the image of `x` in `B r ⊗[R] M` lies in `N r`, then
for every `r'` some power of `r` moves the image of `x` in `B r' ⊗[R] M` into `N r'`. -/
private theorem exists_pow_smul_rTensor_mem
    (hN : GlueCompatible N) {r : s} {x : A ⊗[R] M}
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
  -- along it is described by `rTensor_mem_ker_baseChangeMkQ_iff` for the localization of
  -- `B r'` at `r`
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
private theorem rTensor_mem_iff_exists_pow_smul_mem (hs : Ideal.span s = ⊤) (hN : GlueCompatible N)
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
theorem ker_baseChangeMkQ_glueSubmodule (hs : Ideal.span s = ⊤) (hN : GlueCompatible N)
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
theorem eq_glueSubmodule_iff (hs : Ideal.span s = ⊤) (hN : GlueCompatible N)
    (K : Submodule A (A ⊗[R] M)) :
    K = glueSubmodule N ↔ ∀ r : s, (baseChangeMkQ (B r) K).ker = N r := by
  refine ⟨fun h r ↦ h ▸ ker_baseChangeMkQ_glueSubmodule N hs hN r, fun h ↦ ?_⟩
  apply eq_of_ker_baseChangeMkQ_eq s hs (B := B)
  intro r
  rw [h r, ker_baseChangeMkQ_glueSubmodule N hs hN r]

-- Mathlib's `baseChangeMkQEquiv` has an unexposed body and no evaluation lemma, so the definition
-- uses the first isomorphism theorem for `baseChangeMkQ` directly.
/-- The quotient by the glued submodule has the prescribed local quotients: its base change to
`B r` is the quotient of `B r ⊗[R] M` by `N r`, through the map `baseChangeMkQ`
(`Module.Grassmannian.glueSubmoduleQuotientEquiv_mk`). -/
noncomputable def glueSubmoduleQuotientEquiv (hs : Ideal.span s = ⊤) (hN : GlueCompatible N)
    (r : s) : ((B r ⊗[R] M) ⧸ N r) ≃ₗ[B r] B r ⊗[A] ((A ⊗[R] M) ⧸ glueSubmodule N) :=
  Submodule.quotEquivOfEq _ _ (ker_baseChangeMkQ_glueSubmodule N hs hN r).symm ≪≫ₗ
    (baseChangeMkQ (B r) (glueSubmodule N)).quotKerEquivOfSurjective
      (baseChangeMkQ_surjective (glueSubmodule N))

/-- On the class of `x`, the equivalence is the base change map `baseChangeMkQ`. -/
@[simp]
theorem glueSubmoduleQuotientEquiv_mk (hs : Ideal.span s = ⊤) (hN : GlueCompatible N)
    (r : s) (x : B r ⊗[R] M) :
    glueSubmoduleQuotientEquiv N hs hN r (Submodule.Quotient.mk x) =
      baseChangeMkQ (B r) (glueSubmodule N) x := by
  simp [glueSubmoduleQuotientEquiv]

/-- Finite projective quotients glue over a standard Zariski cover, even when their ranks
vary from one open set to another. -/
theorem finite_projective_quotient_glueSubmodule (hs : Ideal.span s = ⊤) (hN : GlueCompatible N)
    [∀ r : s, Module.Finite (B r) ((B r ⊗[R] M) ⧸ N r)]
    [∀ r : s, Module.Projective (B r) ((B r ⊗[R] M) ⧸ N r)] :
    Module.Finite A ((A ⊗[R] M) ⧸ glueSubmodule N) ∧
      Module.Projective A ((A ⊗[R] M) ⧸ glueSubmodule N) := by
  let Q := (A ⊗[R] M) ⧸ glueSubmodule N
  have hfin (r : s) : Module.Finite (B r) (B r ⊗[A] Q) :=
    Module.Finite.equiv (glueSubmoduleQuotientEquiv N hs hN r)
  have hproj (r : s) : Module.Projective (B r) (B r ⊗[A] Q) :=
    Module.Projective.of_equiv (glueSubmoduleQuotientEquiv N hs hN r)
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
  have hcompat := (glueCompatible_toSubmodule_iff N).mpr hN
  obtain ⟨hfin, hproj⟩ := finite_projective_quotient_glueSubmodule
    (fun r ↦ (N r).toSubmodule) hs hcompat
  have := hfin
  have := hproj
  refine ⟨{ toSubmodule := glueSubmodule (fun r ↦ (N r).toSubmodule)
            finite_quotient := inferInstance
            projective_quotient := inferInstance
            rankAtStalk_eq := fun p ↦ ?_ }, fun r ↦ ?_⟩
  · -- the rank of the glued quotient at `p` is read off a localization `B r` with `r ∉ p`
    obtain ⟨r, hr⟩ : ∃ r : s, r.val ∉ p.asIdeal := by
      by_contra! h
      exact p.isPrime.ne_top (eq_top_iff.mpr (hs ▸ Ideal.span_le.mpr fun x hx ↦ h ⟨x, hx⟩))
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (B r))) := by
      rw [PrimeSpectrum.localization_away_comap_range (B r) r.val]
      exact hr
    rw [← rankAtStalk_baseChange, ← rankAtStalk_eq_of_equiv
      (glueSubmoduleQuotientEquiv (fun r ↦ (N r).toSubmodule) hs hcompat r)]
    exact (N r).rankAtStalk_eq q
  · ext : 1
    rw [map_toAlgHom_toSubmodule]
    exact ker_baseChangeMkQ_glueSubmodule (fun r ↦ (N r).toSubmodule) hs hcompat r

end Glue

section Pi

variable {ι : Type w} [Finite ι] {B : ι → Type w} [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]

/-- **Points over a finite product are determined factorwise.** A point of the Grassmannian over a
finite product of algebras `∏ i, B i` is determined by its base changes to the factors `B i`. Each
projection `∏ i, B i → B i` is the localization away from the idempotent `Pi.single i 1`. -/
theorem eq_of_forall_map_evalAlgHom {N N' : G(k, (∀ i, B i) ⊗[R] M; ∀ i, B i)}
    (h : ∀ i, map (Pi.evalAlgHom R B i) N = map (Pi.evalAlgHom R B i) N') : N = N' := by
  classical
  cases nonempty_fintype ι
  refine eq_of_le fun x hx ↦ ?_
  -- write `x` as the sum of its components `Pi.single i 1 • x`
  rw [← one_smul (∀ i, B i) x, ← Finset.univ_sum_single (1 : ∀ i, B i), Finset.sum_smul]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  let _ : Algebra (∀ i, B i) (B i) := (Pi.evalAlgHom R B i).toAlgebra
  have : IsScalarTower R (∀ i, B i) (B i) := .of_algebraMap_eq fun _ ↦ rfl
  have he : IsIdempotentElem (Pi.single i 1 : ∀ i, B i) := by
    simp [IsIdempotentElem, ← Pi.single_mul_left]
  have : IsLocalization.Away (Pi.single i 1 : ∀ i, B i) (B i) :=
    IsLocalization.away_of_isIdempotentElem he (RingHom.ker_evalRingHom _ _)
      (Pi.evalRingHom B i).surjective
  have hf : IsScalarTower.toAlgHom R (∀ i, B i) (B i) = Pi.evalAlgHom R B i :=
    AlgHom.ext fun _ ↦ rfl
  have hx' := rTensor_mem_map (Pi.evalAlgHom R B i) hx
  rw [h i, ← hf, rTensor_mem_map_iff (.powers (Pi.single i 1))] at hx'
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hx'
  have : (Pi.single i 1 : ∀ i, B i) = Pi.single i 1 * Pi.single i 1 ^ n := by
    rw [← pow_succ', he.pow_succ_eq]
  simp only [Pi.one_apply]
  rw [this, mul_smul]
  exact Submodule.smul_mem _ _ hn

end Pi

end Module.Grassmannian
