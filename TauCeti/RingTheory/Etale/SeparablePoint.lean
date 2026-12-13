/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Unramified.Field
import TauCeti.RingTheory.MvPolynomial.SeparablePoint

/-!
# Étale algebras over affine space have dense separable closed points

Let `B` be an étale algebra over a polynomial ring `k[Xᵢ]` over an arbitrary field `k`. Then the
maximal ideals of `B` whose residue field is a finite separable extension of `k` are dense in
`Spec B`; in particular, if `B` is nonzero, such a maximal ideal exists.

For any nonempty open subset `U` of `Spec B`, the image of `U` in affine space is a nonempty open
subset, so it contains a nonempty basic open `D(h)`. By
`MvPolynomial.exists_isMaximal_notMem_isSeparable`, `h` avoids some maximal ideal `m` of `k[Xᵢ]`
whose residue field is a finite separable extension of `k`. Any prime `q ∈ U` lying over `m` is
maximal with residue field finite and separable over `k[Xᵢ] ⧸ m`, hence over `k`.

## Main results

* `TauCeti.Algebra.Etale.dense_isMaximal_isSeparable`: the maximal ideals of an étale algebra over
  a polynomial ring over a field `k` whose residue field is a finite separable extension of `k` are
  dense in its prime spectrum.
* `TauCeti.Algebra.Etale.exists_isMaximal_isSeparable`: a nonzero étale algebra over a polynomial
  ring over a field `k` has a maximal ideal whose residue field is a finite separable extension of
  `k`.

## References

* [The Stacks Project, Tag 056U](https://stacks.math.columbia.edu/tag/056U): the closed points
  of a smooth scheme over a field with separable residue field are dense.
-/

public section

open MvPolynomial

namespace TauCeti.Algebra

/-- The maximal ideals of an étale algebra over a polynomial ring over a field `k` whose residue
field is a finite separable extension of `k` are dense in its prime spectrum. -/
theorem Etale.dense_isMaximal_isSeparable (k σ B : Type*) [Field k] [CommRing B] [Algebra k B]
    [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
    [Algebra.Etale (MvPolynomial σ k) B] :
    Dense {q : PrimeSpectrum B | q.asIdeal.IsMaximal ∧ Module.Finite k (B ⧸ q.asIdeal) ∧
      Algebra.IsSeparable k (B ⧸ q.asIdeal)} := by
  let R := MvPolynomial σ k
  refine dense_iff_inter_open.mpr fun U hU ⟨Q, hQ⟩ ↦ ?_
  -- The image of `U` in affine space is nonempty and open, so it contains a basic open `D(h)`.
  obtain ⟨_, ⟨h, rfl⟩, hQh, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_image_of_mem _ hQ)
      (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := R) U hU)
  have h0 : h ≠ 0 := by rintro rfl; simp at hQh
  -- Pick a maximal ideal `m` outside `V(h)` with finite separable residue field, and lift to `U`.
  obtain ⟨m, hm_max, hhm, hm_fin, hm_sep⟩ := h.exists_isMaximal_notMem_isSeparable h0
  obtain ⟨q, hqU, hq⟩ := @hsub ⟨m, hm_max.isPrime⟩ ((PrimeSpectrum.mem_basicOpen _ _).mpr hhm)
  have : q.asIdeal.LiesOver m := ⟨congrArg PrimeSpectrum.asIdeal hq.symm⟩
  -- Unramifiedness makes `B ⧸ q` finite and separable over `R ⧸ m`, hence over `k`.
  let := Ideal.Quotient.field m
  have : Algebra.FormallyUnramified R (B ⧸ q.asIdeal) := .comp _ B _
  have : Algebra.FormallyUnramified (R ⧸ m) (B ⧸ q.asIdeal) := .of_restrictScalars R _ _
  have : Algebra.EssFiniteType (R ⧸ m) (B ⧸ q.asIdeal) := .of_comp R _ _
  have := Algebra.FormallyUnramified.finite_of_free (R ⧸ m) (B ⧸ q.asIdeal)
  have hmax_q : q.asIdeal.IsMaximal := Ideal.Quotient.maximal_of_isField _ <|
    (Algebra.IsIntegral.isField_iff_isField (algebraMap (R ⧸ m) _).injective).mp (Field.toIsField _)
  let := Ideal.Quotient.field q.asIdeal
  have := Algebra.FormallyUnramified.isSeparable (R ⧸ m) (B ⧸ q.asIdeal)
  exact ⟨q, hqU, hmax_q, .trans (R ⧸ m) _, .trans k (R ⧸ m) _⟩

/-- A nonzero étale algebra over a polynomial ring over a field `k` has a maximal ideal whose
residue field is a finite separable extension of `k`. -/
theorem Etale.exists_isMaximal_isSeparable (k σ B : Type*) [Field k] [CommRing B] [Nontrivial B]
    [Algebra k B] [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
    [Algebra.Etale (MvPolynomial σ k) B] :
    ∃ q : Ideal B, q.IsMaximal ∧ Module.Finite k (B ⧸ q) ∧ Algebra.IsSeparable k (B ⧸ q) := by
  obtain ⟨q, -, hq⟩ := (dense_isMaximal_isSeparable k σ B).inter_open_nonempty
    Set.univ isOpen_univ Set.univ_nonempty
  exact ⟨q.asIdeal, hq⟩

end TauCeti.Algebra
