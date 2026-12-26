/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.DirectSum.DecompositionPi

import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Smooth.Quotient
import TauCeti.Algebra.Module.GradedModule.Flat
import TauCeti.Algebra.Module.GradedModule.Nakayama.Basic
import TauCeti.Algebra.Module.GradedModule.Span

/-!
# Graded modules over a polynomial ring that are flat over a local base

Let `R` be a local ring, `S = R[xₛ : s ∈ σ]` a polynomial ring in finitely many variables, graded by
total degree, and `H` a submodule of a finite free module `S^κ` which is spanned by vectors of
homogeneous polynomials of the same degree. If `S^κ ⧸ H` is flat over `R`, then `H` is finitely
generated, so `S^κ ⧸ H` is a finitely presented `S`-module. This is a case of the finite
presentation of flat graded modules over a local base [Stacks, Tag 053C]: the variables have degree
one, and the module is generated in degree zero. The ring `R` need not be Noetherian.

## Proof

Let `m` be the maximal ideal of `R`. By Hilbert's basis theorem over the residue field, finitely
many of the given vectors generate a submodule `N` with `H ≤ N + m S^κ`. Flatness of the
quotient gives `H ∩ m S^κ = m H`, so `H = N + m H`. The graded pieces of `S^κ ⧸ H` are finitely
generated and flat over the local ring `R`, hence free, so the graded pieces of `H` are direct
summands of those of `S^κ` and are finitely generated. Now Nakayama's lemma in each degree gives
`H = N`.

## Main results

* `MvPolynomial.isHomogeneous_span_of_forall_isHomogeneous`: a submodule of `S^κ` spanned by vectors
  of homogeneous polynomials of the same degree is homogeneous.
* `MvPolynomial.fg_span_of_flat_quotient`: the statement above.

## References

* [The Stacks Project, Lemma 15.26.3, Tag 053C](https://stacks.math.columbia.edu/tag/053C)
-/

public section

open DirectSum IsLocalRing TauCeti

namespace MvPolynomial

variable {σ κ R : Type*}

attribute [local instance] gradedAlgebra

/-- Let `S` be a polynomial ring, and let the finite free module `S^κ` be graded by the vectors of
homogeneous polynomials of the same degree. A submodule which is spanned by such vectors is
homogeneous. -/
theorem isHomogeneous_span_of_forall_isHomogeneous [CommSemiring R] [Finite κ]
    {T : Set (κ → MvPolynomial σ R)} (hT : ∀ F ∈ T, ∃ d, ∀ i, (F i).IsHomogeneous d) :
    SetLike.IsHomogeneous (fun d ↦ Submodule.pi Set.univ fun _ : κ ↦ homogeneousSubmodule σ R d)
      (Submodule.span (MvPolynomial σ R) T) := fun d F hF ↦ by
  have : SetLike.GradedSMul (homogeneousSubmodule σ R)
      fun d ↦ Submodule.pi Set.univ fun _ : κ ↦ homogeneousSubmodule σ R d :=
    ⟨fun _ _ _ _ ha hF i hi ↦ SetLike.GradedMul.mul_mem ha (hF i hi)⟩
  simpa using InternalGrading.isHomogeneous_span_of_gradedSMul (homogeneousSubmodule σ R)
    (G := .ofDecomposition fun d ↦ Submodule.pi Set.univ fun _ : κ ↦ homogeneousSubmodule σ R d) T
    (by simpa using hT) d hF

variable [CommRing R] [IsLocalRing R] [Finite σ] [Finite κ]

/-- Hilbert's basis theorem over the residue field of a local ring `R` with maximal ideal `m`: a
submodule of `S^κ`, for `S` a polynomial ring over `R` in finitely many variables, is spanned modulo
`m S^κ` by finitely many elements of any given spanning set. -/
private theorem exists_finset_span_le_span_sup_smul_top (T : Set (κ → MvPolynomial σ R)) :
    ∃ T₀ : Finset (κ → MvPolynomial σ R), ↑T₀ ⊆ T ∧ Submodule.span (MvPolynomial σ R) T ≤
      Submodule.span (MvPolynomial σ R) (T₀ : Set (κ → MvPolynomial σ R)) ⊔
        (maximalIdeal R).map (algebraMap R (MvPolynomial σ R)) • ⊤ := by
  classical
  let J := (maximalIdeal R).map (algebraMap R (MvPolynomial σ R))
  let mL : Submodule (MvPolynomial σ R) (κ → MvPolynomial σ R) := J • ⊤
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have : IsNoetherianRing (MvPolynomial σ R ⧸ J) := isNoetherianRing_of_ringEquiv _
    (quotientEquivQuotientMvPolynomial (maximalIdeal R)).toRingEquiv
  have : Module.Finite (MvPolynomial σ R ⧸ J) ((κ → MvPolynomial σ R) ⧸ mL) :=
    .of_restrictScalars_finite (MvPolynomial σ R) _ _
  have : IsNoetherian (MvPolynomial σ R) ((κ → MvPolynomial σ R) ⧸ mL) :=
    isNoetherian_mk <| (Submodule.orderIsoOfAlgebraMapSurjective (S := MvPolynomial σ R ⧸ J)
      Ideal.Quotient.mk_surjective).symm.toOrderEmbedding.dual.wellFounded (isNoetherian_iff.1
        (inferInstanceAs (IsNoetherian (MvPolynomial σ R ⧸ J) _)))
  have h := IsNoetherian.noetherian ((Submodule.span (MvPolynomial σ R) T).map mL.mkQ)
  rw [Submodule.map_span, Submodule.fg_span_iff_fg_span_finset_subset] at h
  obtain ⟨T₁, hT₁, h⟩ := h
  obtain ⟨T₀, hT₀, rfl⟩ := Finset.subset_set_image_iff.1 hT₁
  refine ⟨T₀, hT₀, ?_⟩
  rw [← Submodule.map_span, Finset.coe_image, ← Submodule.map_span] at h
  rw [sup_comm, ← mL.comap_map_mkQ, ← h]
  exact Submodule.le_comap_map _ _

/-- Let `R` be a local ring and `S` a polynomial ring over `R` in finitely many variables. If a
submodule `H` of the finite free module `S^κ` is spanned by vectors of homogeneous polynomials of
the same degree, and `S^κ ⧸ H` is flat over `R`, then `H` is finitely generated
(cf. Stacks, Tag 053C). -/
theorem fg_span_of_flat_quotient {T : Set (κ → MvPolynomial σ R)}
    (hT : ∀ F ∈ T, ∃ d, ∀ i, (F i).IsHomogeneous d)
    [Module.Flat R ((κ → MvPolynomial σ R) ⧸ Submodule.span (MvPolynomial σ R) T)] :
    (Submodule.span (MvPolynomial σ R) T).FG := by
  classical
  set H := Submodule.span (MvPolynomial σ R) T
  let m := maximalIdeal R
  let G : InternalGrading R (κ → MvPolynomial σ R) ℕ := .ofDecomposition
    fun d ↦ Submodule.pi Set.univ fun _ : κ ↦ homogeneousSubmodule σ R d
  have hG {T' : Set (κ → MvPolynomial σ R)} (hT' : ∀ F ∈ T', ∃ d, ∀ i, (F i).IsHomogeneous d) :
      SetLike.IsHomogeneous G.piece (Submodule.span (MvPolynomial σ R) T') := fun d F hF ↦ by
    simpa [G] using isHomogeneous_span_of_forall_isHomogeneous hT' d hF
  have hH : SetLike.IsHomogeneous G.piece H := hG hT
  have hpiece (d : ℕ) : ((G.submodule H hH).piece d).FG := by
    have : Module.Finite R (G.piece d) := by
      rw [InternalGrading.ofDecomposition_piece]
      exact .of_fg (Submodule.fg_pi fun _ ↦ homogeneousSubmodule_fg σ R d)
    exact Module.Finite.iff_fg.1 (G.finite_submodule_piece_of_flat_quotient H hH d)
  -- Finitely many elements of `T` span `H` modulo `m H`, hence span `H`.
  obtain ⟨T₀, hT₀, hHT₀⟩ := exists_finset_span_le_span_sup_smul_top T
  let N := Submodule.span (MvPolynomial σ R) (T₀ : Set (κ → MvPolynomial σ R))
  have hNH : N ≤ H := Submodule.span_mono hT₀
  have key : (N.comap H.subtype).restrictScalars R = ⊤ := by
    refine Submodule.IsHomogeneous.eq_top_of_sup_smul_eq_top (ℳ := (G.submodule H hH).piece)
      (I := m) (fun d x hx ↦ ?_) hpiece (ringJacobson_eq_maximalIdeal (R := R)).ge ?_
    · simpa using hG (fun F hF ↦ hT F (hT₀ hF)) d hx
    · refine eq_top_iff.2 fun ⟨F, hF⟩ _ ↦ ?_
      obtain ⟨n, hn, x, hx, rfl⟩ := Submodule.mem_sup.1 (hHT₀ hF)
      have hxH : x ∈ H := (Submodule.add_mem_iff_right H (hNH hn)).1 hF
      have hx' : x ∈ LinearMap.ker (H.mkQ.restrictScalars R) ⊓ m • ⊤ := by
        refine ⟨by simpa using hxH, ?_⟩
        rwa [← Submodule.restrictScalars_top R (MvPolynomial σ R), ← Ideal.smul_restrictScalars]
      rw [LinearMap.ker_inf_smul_top_eq_smul_of_flat m _ H.mkQ_surjective,
        LinearMap.ker_restrictScalars, Submodule.ker_mkQ] at hx'
      exact add_mem (Submodule.mem_sup_left (x := (⟨n, hNH hn⟩ : H)) hn) (Submodule.mem_sup_right
        ((Submodule.mem_smul_top_iff m (H.restrictScalars R) ⟨x, hxH⟩).2 hx'))
  exact ⟨T₀, hNH.antisymm fun F hF ↦ by simpa using key.ge (Submodule.mem_top (x := ⟨F, hF⟩))⟩

end MvPolynomial
