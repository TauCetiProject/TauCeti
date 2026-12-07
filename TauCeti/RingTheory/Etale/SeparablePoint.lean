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
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Unramified.Field

/-!
# Étale algebras over affine space have dense separable closed points

Let `B` be an étale algebra over a polynomial ring `k[Xᵢ]` over an arbitrary field `k`. Then the
maximal ideals of `B` whose residue field is a finite separable extension of `k` are dense in
`Spec B`; in particular, if `B` is nonzero, such a maximal ideal exists.

For any nonempty open subset `U` of `Spec B`, the image of `U` in affine space is a nonempty open
subset, so it contains a nonempty basic open `D(h)`. Over an infinite field `k`, `h` does not
vanish at some `k`-rational point `x`, giving a maximal ideal `m` with `h ∉ m` and residue field
`k`; over a finite (hence perfect) field `k`, restricting to the finitely many variables of `h`
and applying Zariski's lemma yields a maximal ideal `m` with `h ∉ m` and finite separable residue
field over `k`. Any prime `q ∈ U` lying over `m` is maximal with residue field finite and
separable over `k[Xᵢ] ⧸ m`, hence over `k`.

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
  -- Find a surjection `φ : R →ₐ[k] L` onto a finite separable field `L` with `φ h ≠ 0`.
  obtain ⟨L, _, _, _, _, φ, hsurj, hφ⟩ : ∃ (L : Type _) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧ Algebra.IsSeparable k L ∧
      ∃ φ : R →ₐ[k] L, Function.Surjective φ ∧ φ h ≠ 0 := by
    cases finite_or_infinite k
    · obtain ⟨n, f, hf, h₀, rfl⟩ := exists_fin_rename h
      obtain ⟨M, hM, hh₀M⟩ : ∃ M : Ideal (MvPolynomial (Fin n) k), M.IsMaximal ∧ h₀ ∉ M := by
        by_contra! H
        have hbot : h₀ ∈ (⊥ : Ideal (MvPolynomial (Fin n) k)) :=
          isJacobsonRing_iff_prime_eq.mp (inferInstance : IsJacobsonRing (MvPolynomial (Fin n) k))
            ⊥ Ideal.isPrime_bot ▸ Ideal.mem_sInf.mpr fun M hM ↦ H M hM.2
        exact h0 (by rw [Ideal.mem_bot.mp hbot, map_zero])
      let := Ideal.Quotient.field M
      have := finite_of_finite_type_of_isJacobsonRing k (MvPolynomial (Fin n) k ⧸ M)
      have hretract (p) : aeval (R := k) (Function.extend f X 0) (rename f p) = p := by
        simp [aeval_rename, Function.extend_comp hf, aeval_X_left_apply]
      exact ⟨MvPolynomial (Fin n) k ⧸ M, _, _, ‹_›, Algebra.IsAlgebraic.isSeparable_of_perfectField,
        (Ideal.Quotient.mkₐ k M).comp (aeval (Function.extend f X 0)),
        Ideal.Quotient.mk_surjective.comp fun p ↦ ⟨rename f p, hretract p⟩,
        by simpa [hretract h₀, Ideal.Quotient.eq_zero_iff_mem] using hh₀M⟩
    · obtain ⟨x, hx⟩ : ∃ x, eval x h ≠ 0 :=
        not_forall.mp fun H ↦ h0 (funext fun x ↦ by simpa using H x)
      exact ⟨k, _, _, inferInstance, inferInstance, aeval x, fun a ↦ ⟨C a, eval_C a⟩, hx⟩
  -- Lift `m = ker φ` to `q ∈ U`; unramifiedness makes `B ⧸ q` finite and separable over `R ⧸ m`.
  let m := RingHom.ker φ
  have hm_max : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  have : Module.Finite k (R ⧸ m) := .equiv e.symm.toLinearEquiv
  have : Algebra.IsSeparable k (R ⧸ m) := AlgEquiv.Algebra.isSeparable e.symm
  obtain ⟨q, hqU, hq⟩ := @hsub ⟨m, hm_max.isPrime⟩ hφ
  have : q.asIdeal.LiesOver m := ⟨congrArg PrimeSpectrum.asIdeal hq.symm⟩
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
