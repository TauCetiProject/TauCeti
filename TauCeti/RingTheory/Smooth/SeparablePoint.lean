/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.RingTheory.Etale.SeparablePoint
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Smooth algebras over a field have points with separable residue field

Let `A` be a nonzero smooth algebra over a field `k`. Then `A` has a maximal ideal `m` whose
residue field `A ⧸ m` is a finite separable extension of `k`. Geometrically, a nonempty smooth
scheme over `k` has a closed point with finite separable residue field, so it acquires a rational
point over a finite separable extension of `k`. This supplies rational points after a finite
separable extension of a field that need not be perfect, such as the fraction field of a discrete
valuation ring.

After inverting an element `f` outside some maximal ideal, `A` becomes étale over a polynomial ring
`k[X₁, …, Xₙ]`, so `TauCeti.Algebra.Etale.exists_isMaximal_isSeparable` produces a maximal ideal
`q` of `A[1/f]` whose residue field is finite and separable over `k`. Contracting `q` to `A` gives
a maximal ideal of `A` with the same property.

Applied to the localizations `A[1/a]`, this shows that the points of `A` with values in a separably
closed extension `K` of `k` detect the nonzero elements of `A`: for `a ≠ 0` the localization is
nonzero because `A` is reduced, and its point with separable residue field embeds in `K`.

Applied to the fibres of a smooth faithfully flat map `A → B`, it shows that every point of `A` with
values in a separably closed field lifts to `B`.

## Main results

* `TauCeti.Algebra.Smooth.exists_isMaximal_isSeparable`: a nonzero smooth algebra over a field
  `k` has a maximal ideal whose residue field is a finite separable extension of `k`.
* `TauCeti.Algebra.Smooth.exists_isGalois_nonempty_algHom`: a nonzero smooth algebra over a field
  `k` has a point with values in a finite Galois extension of `k`.
* `TauCeti.Algebra.Smooth.exists_algHom_apply_ne_zero`: a nonzero element of a smooth `k`-algebra is
  nonzero at some point with values in a given separably closed extension of `k`.
* `AlgHom.surjective_comp_right_of_smooth`: precomposition along a smooth faithfully flat map is
  surjective on points with values in a separably closed field.
* `TauCeti.Algebra.Smooth.isSeparable`: a field extension that is smooth is separable.

## References

* [The Stacks Project, Tag 056U](https://stacks.math.columbia.edu/tag/056U): the closed points
  of a smooth scheme over a field with separable residue field are dense.
-/

public section

namespace TauCeti.Algebra

/-- A nonzero smooth algebra over a field `k` has a maximal ideal whose residue field is a finite
separable extension of `k`. -/
theorem Smooth.exists_isMaximal_isSeparable (k A : Type*) [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.Smooth k A] :
    ∃ m : Ideal A, m.IsMaximal ∧ Module.Finite k (A ⧸ m) ∧ Algebra.IsSeparable k (A ⧸ m) := by
  obtain ⟨p, hp⟩ := Ideal.exists_maximal A
  -- After inverting some `f`, the algebra is étale over a polynomial ring.
  obtain ⟨f, hfp, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  have : Nontrivial (Localization.Away f) :=
    (IsLocalization.toLocalizationMap (Submonoid.powers f) _).nontrivial <| by
      rintro ⟨r, hr⟩; exact hfp (hp.isPrime.mem_of_pow_mem r (by simp [hr]))
  obtain ⟨q, hq, hfin, hsep⟩ :=
    Etale.exists_isMaximal_isSeparable k (Fin n) (Localization.Away f)
  -- The quotient of `A` by the kernel of `A → A[1/f] ⧸ q` embeds into the finite separable
  -- extension `A[1/f] ⧸ q`.
  let := Ideal.Quotient.field q
  let φ : A →ₐ[k] Localization.Away f ⧸ q := IsScalarTower.toAlgHom k A _
  have hφ : Function.Injective (Ideal.kerLiftAlg φ) := Ideal.kerLiftAlg_injective φ
  have : (RingHom.ker (φ : A →+* Localization.Away f ⧸ q)).IsPrime := RingHom.ker_isPrime _
  have : Module.Finite k (A ⧸ RingHom.ker (φ : A →+* Localization.Away f ⧸ q)) :=
    .of_injective (Ideal.kerLiftAlg φ).toLinearMap hφ
  have hfield : IsField (A ⧸ RingHom.ker (φ : A →+* Localization.Away f ⧸ q)) :=
    (Algebra.IsIntegral.isField_iff_isField (algebraMap k _).injective).mp (Field.toIsField k)
  exact ⟨_, Ideal.Quotient.maximal_of_isField _ hfield, inferInstance,
    ⟨fun x ↦ (isSeparable_map_iff _ hφ).mp (Algebra.IsSeparable.isSeparable k _)⟩⟩

/-- A nonzero smooth algebra over a field `k` has a point with values in a finite Galois extension
of `k`. -/
theorem Smooth.exists_isGalois_nonempty_algHom.{w} (k : Type*) (A : Type w) [Field k] [CommRing A]
    [Nontrivial A] [Algebra k A] [Algebra.Smooth k A] :
    ∃ (L : Type w) (_ : Field L) (_ : Algebra k L),
      FiniteDimensional k L ∧ IsGalois k L ∧ Nonempty (A →ₐ[k] L) := by
  obtain ⟨m, hm, hfin, hsep⟩ := exists_isMaximal_isSeparable k A
  let := Ideal.Quotient.field m
  exact ⟨IntermediateField.normalClosure k (A ⧸ m) (AlgebraicClosure (A ⧸ m)), inferInstance,
    inferInstance, inferInstance, inferInstance,
    ⟨(IsScalarTower.toAlgHom k (A ⧸ m) _).comp (Ideal.Quotient.mkₐ k m)⟩⟩

/-- **Separably closed points detect nonzero elements of a smooth algebra.** Let `A` be a smooth
algebra over a field `k` and `K` a separably closed extension of `k`. For every nonzero `a : A`
there is a `k`-algebra map `A → K` that does not vanish at `a`. -/
theorem Smooth.exists_algHom_apply_ne_zero {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] (K : Type*) [Field K] [Algebra k K] [IsSepClosed K] {a : A}
    (ha : a ≠ 0) : ∃ x : A →ₐ[k] K, x a ≠ 0 := by
  have := isReduced_of_smooth k A
  have : Nontrivial (Localization.Away a) :=
    (IsLocalization.toLocalizationMap (Submonoid.powers a) _).nontrivial <| by
      rintro ⟨n, hn⟩
      exact ha (eq_zero_of_pow_eq_zero hn)
  have : Algebra.Smooth A (Localization.Away a) := .of_isLocalization_Away a
  have : Algebra.Smooth k (Localization.Away a) := .comp k A _
  obtain ⟨m, hm, -, hsep⟩ := exists_isMaximal_isSeparable k (Localization.Away a)
  let := Ideal.Quotient.field m
  let ψ : (Localization.Away a ⧸ m) →ₐ[k] K := IsSepClosed.lift
  refine ⟨(ψ.comp (IsScalarTower.toAlgHom k (Localization.Away a) _)).comp
    (IsScalarTower.toAlgHom k A (Localization.Away a)), ?_⟩
  exact ((IsLocalization.Away.algebraMap_isUnit a).map
    (ψ.comp (IsScalarTower.toAlgHom k (Localization.Away a) _))).ne_zero

/-- A field extension `K / k` with `K` smooth over `k` is separable. -/
theorem Smooth.isSeparable (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra.Smooth k K] :
    Algebra.IsSeparable k K := by
  obtain ⟨m, hm, -, hsep⟩ := exists_isMaximal_isSeparable k K
  obtain rfl : m = ⊥ := Ideal.eq_bot_of_prime m
  exact AlgEquiv.Algebra.isSeparable (AlgEquiv.quotientBot k K)

end TauCeti.Algebra

open scoped TensorProduct in
/-- Precomposition along a smooth faithfully flat map is surjective on points valued in a separably
closed field over the base ring. For algebraically closed fields it is enough that the map is
faithfully flat of finite type, see `AlgHom.surjective_comp_right_of_faithfullyFlat`. -/
theorem AlgHom.surjective_comp_right_of_smooth {k A B K : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [Field K] [Algebra k K] [IsSepClosed K]
    (f : A →ₐ[k] B) (hflat : f.toRingHom.FaithfullyFlat) (hf : f.toRingHom.Smooth) :
    Function.Surjective (fun q : B →ₐ[k] K ↦ q.comp f) := by
  intro p
  let := f.toAlgebra
  let := p.toAlgebra
  have : Algebra.Smooth A B := hf
  have : Module.FaithfullyFlat A B := hflat
  have : IsScalarTower k A B := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : IsScalarTower k A K := .of_algebraMap_eq fun r ↦ (p.commutes r).symm
  -- The fibre `K ⊗[A] B` over the point is a nonzero smooth `K`-algebra, so it has a `K`-point.
  have : Nontrivial (K ⊗[A] B) := Module.FaithfullyFlat.rTensor_nontrivial A B K
  obtain ⟨q, -⟩ :=
    TauCeti.Algebra.Smooth.exists_algHom_apply_ne_zero (k := K) (A := K ⊗[A] B) K one_ne_zero
  let q' : B →ₐ[A] K := (q.restrictScalars A).comp Algebra.TensorProduct.includeRight
  exact ⟨q'.restrictScalars k, AlgHom.ext q'.commutes⟩
