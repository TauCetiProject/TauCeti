/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
public import TauCeti.RepresentationTheory.Tensor.Restricted.Factor

/-!
# Restricted tensor products of representations of `GL_ι(K_v)`

Let `K` be the fraction field of a Dedekind domain `R`, with finite adeles `𝔸_f`. Let `ρ v` be
representations of `GL_ι(K_v)`, for the height one primes `v` of `R`, with vectors `w v` fixed by
`GL_ι(𝒪_v)` for almost all `v`. Their restricted tensor product `⨂'_v ρ v` is a representation of
the restricted product of the groups `GL_ι(K_v)` (`Representation.restrictedTensor`). That group is
`GL_ι(𝔸_f)`, so here `⨂'_v ρ v` is regarded as a representation of `GL_ι(𝔸_f)`. An invertible
matrix `g` acts on a pure tensor by `⨂ₜ f ↦ ⨂ₜ ρ v (g_v) (f v)`, where `g_v` is the component of
`g` at `v`.

`TauCeti.IntegralModel.SIntegerModel.restrictedTensor` is the analogue for the adelic points of any
affine group with an integral model. For `GL_ι` those are Hopf algebra homomorphisms into the
adeles, while the groups here consist of matrices, as in the theory of Whittaker functionals.

## Main definitions

* `Representation.restrictedTensorGL`: the representation of `GL_ι(𝔸_f)`.

## Main results

* `Representation.restrictedTensorGL_tprod`: the action on pure tensors.
* `Representation.restrictedTensorGL_ofAdicCompletionGL_tprodUpdate`: a matrix supported at `v`
  acts on the entry at `v`.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2.
-/

public section

noncomputable section

open Filter IsDedekindDomain FiniteAdeleRing Matrix TauCeti TauCeti.RestrictedTensor

namespace Representation

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq (HeightOneSpectrum R)]
  {k : Type*} [CommSemiring k] {W : HeightOneSpectrum R → Type*} [∀ v, AddCommMonoid (W v)]
  [∀ v, Module k (W v)]
  (ρ : ∀ v : HeightOneSpectrum R, Representation k (GL ι (v.adicCompletion K)) (W v))
  (w : ∀ v, W v)

/-- **The restricted tensor product `⨂'_v ρ v` as a representation of `GL_ι(𝔸_f)`**, for
representations `ρ v` of `GL_ι(K_v)` with vectors `w v` fixed by `GL_ι(𝒪_v)` at almost all `v`. -/
def restrictedTensorGL (hw : ∀ᶠ v in cofinite,
      ∀ g ∈ (GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers K).subtype).range,
        ρ v g (w v) = w v) :
    Representation k (GL ι (FiniteAdeleRing R K)) (RestrictedTensor k W w) :=
  (restrictedTensor ρ w hw).comp (generalLinearGroupContinuousMulEquiv R K ι).toMulEquiv.toMonoidHom

variable {ρ w} (hw : ∀ᶠ v in cofinite,
  ∀ g ∈ (GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers K).subtype).range,
    ρ v g (w v) = w v)

/-- `restrictedTensorGL` is the representation `restrictedTensor` of the restricted product, read
through the isomorphism of `GL_ι(𝔸_f)` with the restricted product of the `GL_ι(K_v)`. -/
theorem restrictedTensorGL_def :
    restrictedTensorGL ρ w hw = (restrictedTensor ρ w hw).comp
      (generalLinearGroupContinuousMulEquiv R K ι).toMulEquiv.toMonoidHom :=
  (rfl)

omit [DecidableEq (HeightOneSpectrum R)] in
include hw in
/-- The components of an invertible matrix over the finite adeles fix almost all references. -/
theorem finite_setOf_map_proj_apply_ref_ne (g : GL ι (FiniteAdeleRing R K)) :
    {v | ρ v (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) g) (w v) ≠
      w v}.Finite := by
  have h := finite_setOf_apply_ref_ne hw (generalLinearGroupContinuousMulEquiv R K ι g)
  simpa only [generalLinearGroupContinuousMulEquiv_apply] using h

/-- `GL_ι(𝔸_f)` acts on pure tensors through the components of the matrices. -/
@[simp]
theorem restrictedTensorGL_tprod (g : GL ι (FiniteAdeleRing R K)) (f : ∀ v, W v)
    (hf : {v | f v ≠ w v}.Finite) :
    restrictedTensorGL ρ w hw g (RestrictedTensor.tprod k w f hf) =
      RestrictedTensor.tprod k w
        (fun v ↦ ρ v (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) g) (f v))
        (finite_setOf_map_ne _ (finite_setOf_map_proj_apply_ref_ne hw g) hf) := by
  -- Both coercions of the isomorphism are the same function; Mathlib has no lemma which says so.
  have hg : (generalLinearGroupContinuousMulEquiv R K ι).toMulEquiv.toMonoidHom g =
      generalLinearGroupContinuousMulEquiv R K ι g := rfl
  simp only [restrictedTensorGL_def, MonoidHom.comp_apply, hg, restrictedTensor_tprod,
    generalLinearGroupContinuousMulEquiv_apply]

/-- An invertible matrix supported at `v` acts on the entry at `v` of a pure tensor. -/
@[simp]
theorem restrictedTensorGL_ofAdicCompletionGL_tprodUpdate (f : ∀ v, W v)
    (hf : {v | f v ≠ w v}.Finite) (v : HeightOneSpectrum R) (g : GL ι (v.adicCompletion K))
    (x : W v) :
    restrictedTensorGL ρ w hw (ofAdicCompletionGL K v g) (tprodUpdate k f hf v x) =
      tprodUpdate k f hf v (ρ v g x) := by
  rw [tprodUpdate_apply, tprodUpdate_apply, restrictedTensorGL_tprod]
  congr 1
  funext u
  obtain rfl | hu := eq_or_ne u v
  · simp
  · simp [hu]

end Representation
