/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Basic
import TauCeti.RingTheory.AdicCompletion.InitialTopology
import TauCeti.Topology.Discrete

/-!
# Limits along the powers of a polynomial are adic completions

For a polynomial `f` over a commutative ring `R`, the polynomial-family limit
`lim_k R[X]/(f ^ k)` along the powers of `f` is Mathlib's `(f)`-adic completion
`AdicCompletion (Ideal.span {f}) R[X]`. Both consist of the compatible families of residues modulo
the powers of `f`, since `(f) ^ k = (f ^ k)`, and the comparison
`TauCeti.PolyFamilyLimit.powAdicCompletionEquiv` keeps the residues, through the isomorphisms
`Polynomial.powQuotEquiv f k : R[X]/(f ^ k) ≃ₐ[R] R[X]/(f) ^ k` of the residue algebras.

## Main definitions

* `TauCeti.PolyFamilyLimit.powAdicCompletionEquiv f`: the isomorphism
  `lim_k R[X]/(f ^ k) ≃ₐ[R] AdicCompletion (Ideal.span {f}) R[X]`.

## Main results

* `TauCeti.PolyFamilyLimit.evalₐ_powAdicCompletionEquiv`,
  `TauCeti.PolyFamilyLimit.proj_powAdicCompletionEquiv_symm`: the comparison and its inverse keep
  the residues modulo `f ^ k`, through `Polynomial.powQuotEquiv f k` and its inverse.
* `TauCeti.PolyFamilyLimit.powAdicCompletionEquiv_fromPoly`,
  `TauCeti.PolyFamilyLimit.powAdicCompletionEquiv_symm_of`: the comparison extends the identity
  of `R[X]`.
* `TauCeti.PolyFamilyLimit.isHomeomorph_powAdicCompletionEquiv`: the comparison is a
  homeomorphism for the adic topology of the extended ideal `(f)`.
-/

public section

open Polynomial

namespace TauCeti

namespace PolyFamilyLimit

variable {R : Type*} [CommRing R] (f : R[X])

/-- The residues of a compatible family modulo the powers of `f` are compatible in the sense of
`AdicCompletion.liftAlgHom`. -/
private theorem factorₐ_comp_powQuotEquiv_comp_proj {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hle)).comp
        ((f.powQuotEquiv n).toAlgHom.comp (proj (g := fun k : ℕ ↦ f ^ k) n)) =
      (f.powQuotEquiv m).toAlgHom.comp (proj m) := AlgHom.ext fun x ↦ by
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Ideal.Quotient.factorₐ_apply]
  rw [← algHomOfDvd_proj (g := fun k : ℕ ↦ f ^ k) (pow_dvd_pow f hle) x,
    powQuotEquiv_algHomOfDvd (pow_dvd_pow f hle) (Ideal.Quotient.factor_mk _)]

/-- The `(f)`-adic element with the residues of a compatible family modulo the powers of `f`. -/
private noncomputable def toAdicCompletion :
    PolyFamilyLimit (fun k : ℕ ↦ f ^ k) →ₐ[R] AdicCompletion (Ideal.span {f}) R[X] :=
  AdicCompletion.liftAlgHom _ (fun k ↦ (f.powQuotEquiv k).toAlgHom.comp (proj k))
    fun hle ↦ factorₐ_comp_powQuotEquiv_comp_proj f hle

/-- The compatible family of residues of an `(f)`-adic element modulo the powers of `f`. -/
private noncomputable def ofAdicCompletion :
    AdicCompletion (Ideal.span {f}) R[X] →ₐ[R] PolyFamilyLimit (fun k : ℕ ↦ f ^ k) :=
  liftCompatAlgHom
    (fun k ↦ (f.powQuotEquiv k).symm.toAlgHom.comp
      ((AdicCompletion.evalₐ (Ideal.span {f}) k).restrictScalars R))
    fun i j hij ↦ AlgHom.ext fun z ↦ by
      -- Both residues are reductions of the residue at `max i j`.
      have h (l : ℕ) (hl : l ≤ max i j) :
          (f.powQuotEquiv l).symm (AdicCompletion.evalₐ _ l z) =
            AdjoinRoot.algHomOfDvd R (f ^ max i j) (f ^ l) (pow_dvd_pow f hl)
              ((f.powQuotEquiv (max i j)).symm (AdicCompletion.evalₐ _ (max i j) z)) := by
        rw [AlgEquiv.symm_apply_eq, powQuotEquiv_algHomOfDvd (pow_dvd_pow f hl)
            (Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right hl)),
          AlgEquiv.apply_symm_apply, AdicCompletion.factor_evalₐ hl]
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgHom.coe_restrictScalars',
        h i (le_max_left i j), h j (le_max_right i j), AdjoinRoot.algHomOfDvd_algHomOfDvd]

private theorem evalₐ_toAdicCompletion (k : ℕ) (x : PolyFamilyLimit (fun k : ℕ ↦ f ^ k)) :
    AdicCompletion.evalₐ _ k (toAdicCompletion f x) = f.powQuotEquiv k (proj k x) :=
  AdicCompletion.evalₐ_liftAlgHom _ _ (fun hle ↦ factorₐ_comp_powQuotEquiv_comp_proj f hle) k x

private theorem proj_ofAdicCompletion (k : ℕ) (z : AdicCompletion (Ideal.span {f}) R[X]) :
    proj k (ofAdicCompletion f z) = (f.powQuotEquiv k).symm (AdicCompletion.evalₐ _ k z) :=
  proj_liftCompatAlgHom _ k z

variable (R) in
/-- **Limits along powers are adic completions.** The limit `lim_k R[X]/(f ^ k)` of the quotients
of `R[X]` by the powers of `f` is the `(f)`-adic completion of `R[X]`; an element corresponds to
the adic element with the same residues modulo the powers of `f`. -/
noncomputable def powAdicCompletionEquiv :
    PolyFamilyLimit (fun k : ℕ ↦ f ^ k) ≃ₐ[R] AdicCompletion (Ideal.span {f}) R[X] :=
  AlgEquiv.ofAlgHom (toAdicCompletion f) (ofAdicCompletion f)
    (AlgHom.ext fun z ↦ AdicCompletion.ext_evalₐ fun k ↦ by
      rw [AlgHom.comp_apply, evalₐ_toAdicCompletion, proj_ofAdicCompletion,
        AlgEquiv.apply_symm_apply, AlgHom.id_apply])
    (AlgHom.ext fun x ↦ ext fun k ↦ by
      rw [AlgHom.comp_apply, proj_ofAdicCompletion, evalₐ_toAdicCompletion,
        AlgEquiv.symm_apply_apply, AlgHom.id_apply])

-- `AlgEquiv.ofAlgHom` applies the map it is built from, so the comparison applies
-- `toAdicCompletion f` by definition.
private theorem powAdicCompletionEquiv_apply (x : PolyFamilyLimit (fun k : ℕ ↦ f ^ k)) :
    powAdicCompletionEquiv R f x = toAdicCompletion f x :=
  rfl

-- Likewise, the inverse of the comparison applies `ofAdicCompletion f` by definition.
private theorem powAdicCompletionEquiv_symm_apply (z : AdicCompletion (Ideal.span {f}) R[X]) :
    (powAdicCompletionEquiv R f).symm z = ofAdicCompletion f z :=
  rfl

/-- The coordinate equation: the residue modulo `(f) ^ k` of the adic element of a family is the
residue of the family modulo `f ^ k`. -/
@[simp]
theorem evalₐ_powAdicCompletionEquiv (k : ℕ) (x : PolyFamilyLimit (fun k : ℕ ↦ f ^ k)) :
    AdicCompletion.evalₐ _ k (powAdicCompletionEquiv R f x) = f.powQuotEquiv k (proj k x) := by
  rw [powAdicCompletionEquiv_apply]
  exact evalₐ_toAdicCompletion f k x

/-- The reconstruction equation: the residue modulo `f ^ k` of the family of an adic element is its
residue modulo `(f) ^ k`. -/
@[simp]
theorem proj_powAdicCompletionEquiv_symm (k : ℕ) (z : AdicCompletion (Ideal.span {f}) R[X]) :
    proj k ((powAdicCompletionEquiv R f).symm z) =
      (f.powQuotEquiv k).symm (AdicCompletion.evalₐ _ k z) := by
  rw [powAdicCompletionEquiv_symm_apply]
  exact proj_ofAdicCompletion f k z

/-- The comparison extends the identity of `R[X]`. -/
@[simp]
theorem powAdicCompletionEquiv_fromPoly (p : R[X]) :
    powAdicCompletionEquiv R f (fromPoly _ p) = AdicCompletion.of _ _ p :=
  AdicCompletion.ext_evalₐ fun k ↦ by
    rw [evalₐ_powAdicCompletionEquiv, proj_fromPoly, powQuotEquiv_mk, AdicCompletion.evalₐ_of]

/-- The inverse of the comparison sends the image of a polynomial in the adic completion to its
image in the limit along the powers of `f`. -/
@[simp]
theorem powAdicCompletionEquiv_symm_of (p : R[X]) :
    (powAdicCompletionEquiv R f).symm (AdicCompletion.of _ _ p) = fromPoly _ p := by
  rw [AlgEquiv.symm_apply_eq, powAdicCompletionEquiv_fromPoly]

/-- The comparison is a homeomorphism for the adic topology of the extended ideal on the adic
completion. As `(f)` is finitely generated, that topology is the inverse-limit topology of the
discrete quotients by the powers of `(f)`. -/
theorem isHomeomorph_powAdicCompletionEquiv :
    @IsHomeomorph _ _ _
      ((Ideal.span {f}).map (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
      (powAdicCompletionEquiv R f) := by
  let : TopologicalSpace (AdicCompletion (Ideal.span {f}) R[X]) :=
    ((Ideal.span {f}).map (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨⟨⟨?_⟩, (powAdicCompletionEquiv R f).injective⟩,
    (powAdicCompletionEquiv R f).surjective⟩
  -- Both topologies are initial for the residues modulo the powers, which correspond under the
  -- bijections `f.powQuotEquiv k`.
  rw [topologicalSpace_eq_iInf_induced,
    AdicCompletion.adicTopology_map_eq_iInf_induced_pow (Submodule.fg_span_singleton f),
    induced_iInf]
  refine iInf_congr fun k ↦ ?_
  have hcomp : (AdicCompletion.evalₐ (Ideal.span {f}) k ∘ powAdicCompletionEquiv R f) =
      f.powQuotEquiv k ∘ proj k :=
    funext (evalₐ_powAdicCompletionEquiv f k)
  rw [induced_compose, hcomp, ← induced_compose,
    TauCeti.induced_bot_of_injective (f.powQuotEquiv k).injective]

end PolyFamilyLimit

end TauCeti
