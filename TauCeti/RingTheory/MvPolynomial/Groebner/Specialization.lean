/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.MvPolynomial.Groebner.Map
public import TauCeti.RingTheory.Spectrum.Prime.BasicCondition

/-!
# Gröbner bases under specialization to a field

Let `A` be a commutative ring, `I` an ideal of `A[σ]` and `G` a set of polynomials over `A`. A
ring map `φ : A →+* K` to a field specializes `G` and `I` coefficientwise, to the set
`map φ '' G` and the ideal `I.map (map φ)` of `K[σ]`. For the algebra map `A →+* κ(p)` to the
residue field of a prime `p`, the specialized ideal is the *fibre ideal* of `I` at `p`.

The kernel `p` of `φ` is a prime of `A`, and `φ` factors through `κ(p)` by an injective map
`κ(p) →+* K` (`Ideal.ResidueField.lift`). Extending the coefficients along a field embedding
changes neither Gröbner bases nor standard monomials (see
`TauCeti.RingTheory.MvPolynomial.Groebner.Map`), so the specialization along `φ` behaves exactly
like the specialization to `κ(p)`: whether `map φ '' G` is a (reduced monic) Gröbner basis, and the
standard monomials of the specialized ideal, depend only on the kernel of `φ`.

Consequently, for any set `S` of primes, `G` specializes to a Gröbner basis at every prime of `S`
exactly when it does so along every ring map to a field whose kernel lies in `S`. For `S` the
carrier of a basic condition `(a, s)` this compares the prime-spectrum description of a branch of a
parametric Gröbner system with the description by field-valued parameter values satisfying
`a = 0` and `s ≠ 0`.

## Main results

* `MonomialOrder.isGroebnerBasis_map_iff_of_ker_eq`: for `φ : A →+* K` with kernel `p`, the image
  of `G` along `φ` is a Gröbner basis of `I.map (map φ)` if and only if its image in `κ(p)[σ]` is a
  Gröbner basis of the fibre ideal of `I` at `p`.
* `MonomialOrder.isReducedGroebnerBasis_map_iff_of_ker_eq`: the same for reduced monic bases.
* `MonomialOrder.standardMonomials_map_of_ker_eq`: the standard monomials of `I.map (map φ)` are
  those of the fibre ideal at the kernel of `φ`.
* `MonomialOrder.forall_isGroebnerBasis_map_residueField_iff`: `G` specializes to Gröbner bases at
  all primes of a set `S` if and only if it does so along all ring maps to fields with kernel in
  `S`.
* `TauCeti.BasicCondition.forall_mem_carrier_isGroebnerBasis_map_iff`: the same for the carrier of
  a basic condition, with the field-valued specializations satisfying the condition.

## References

* Michael Wibmer, *Gröbner bases for families of affine or projective schemes*, J. Symbolic
  Comput. 42 (2007), 803-834, Introduction. arXiv:math/0608019v1.
-/

public section

universe u

open MvPolynomial

namespace MonomialOrder

variable {σ : Type*} {A : Type u} {K : Type*} [CommRing A] [Field K] {m : MonomialOrder σ}
  {φ : A →+* K} {p : Ideal A} [p.IsPrime]

/-- A ring map to a field with kernel `p` is, on polynomials, the specialization to the residue
field `κ(p)` followed by a change of coefficients along a field embedding `κ(p) →+* K`. -/
private theorem exists_map_eq_map_map (hp : RingHom.ker φ = p) :
    ∃ ψ : p.ResidueField →+* K,
      (∀ G : Set (MvPolynomial σ A),
        map φ '' G = map ψ '' (map (algebraMap A p.ResidueField) '' G)) ∧
      ∀ I : Ideal (MvPolynomial σ A),
        I.map (map φ) = (I.map (map (algebraMap A p.ResidueField))).map (map ψ) := by
  have hunit : p.primeCompl ≤ (IsUnit.submonoid K).comap φ :=
    fun a ha ↦ isUnit_iff_ne_zero.2 fun h ↦ ha (hp ▸ h)
  let ψ : p.ResidueField →+* K := Ideal.ResidueField.lift p φ hp.ge hunit
  have hψ :
      (map ψ).comp (map (algebraMap A p.ResidueField)) = (map φ : MvPolynomial σ A →+* _) := by
    have : ψ.comp (algebraMap A p.ResidueField) = φ :=
      RingHom.ext (Ideal.ResidueField.lift_algebraMap p φ hp.ge hunit)
    exact RingHom.ext fun f ↦ by rw [RingHom.comp_apply, map_map, this]
  refine ⟨ψ, fun G ↦ ?_, fun I ↦ ?_⟩
  · simp_rw [Set.image_image, ← RingHom.comp_apply, hψ]
  · rw [Ideal.map_map, hψ]

variable {G : Set (MvPolynomial σ A)} {I : Ideal (MvPolynomial σ A)}

/-- **Gröbner bases along a field-valued specialization.** Let `φ : A →+* K` be a ring map to a
field with kernel `p`. The image of `G` along `φ` is a Gröbner basis of the specialized ideal
`I.map (map φ)` if and only if the image of `G` in `κ(p)[σ]` is a Gröbner basis of the fibre ideal
of `I` at `p`. -/
theorem isGroebnerBasis_map_iff_of_ker_eq (hp : RingHom.ker φ = p) :
    m.IsGroebnerBasis (map φ '' G) (I.map (map φ)) ↔
      m.IsGroebnerBasis (map (algebraMap A p.ResidueField) '' G)
        (I.map (map (algebraMap A p.ResidueField))) := by
  obtain ⟨ψ, hG, hI⟩ := exists_map_eq_map_map (σ := σ) hp
  rw [hG, hI, isGroebnerBasis_map_iff_of_field]

/-- **Reduced Gröbner bases along a field-valued specialization.** Let `φ : A →+* K` be a ring map
to a field with kernel `p`. The image of `G` along `φ` is a reduced monic Gröbner basis of the
specialized ideal `I.map (map φ)` if and only if the image of `G` in `κ(p)[σ]` is a reduced monic
Gröbner basis of the fibre ideal of `I` at `p`. -/
theorem isReducedGroebnerBasis_map_iff_of_ker_eq (hp : RingHom.ker φ = p) :
    m.IsReducedGroebnerBasis (map φ '' G) (I.map (map φ)) ↔
      m.IsReducedGroebnerBasis (map (algebraMap A p.ResidueField) '' G)
        (I.map (map (algebraMap A p.ResidueField))) := by
  obtain ⟨ψ, hG, hI⟩ := exists_map_eq_map_map (σ := σ) hp
  rw [hG, hI, isReducedGroebnerBasis_map_iff_of_field]

variable (m) in
/-- **Standard monomials along a field-valued specialization.** Let `φ : A →+* K` be a ring map to
a field with kernel `p`. The specialized ideal `I.map (map φ)` has the same standard monomials, and
hence the same leading exponents, as the fibre ideal of `I` at `p`. -/
theorem standardMonomials_map_of_ker_eq (hp : RingHom.ker φ = p) (I : Ideal (MvPolynomial σ A)) :
    m.standardMonomials (I.map (map φ)) =
      m.standardMonomials (I.map (map (algebraMap A p.ResidueField))) := by
  obtain ⟨ψ, -, hI⟩ := exists_map_eq_map_map (σ := σ) hp
  rw [hI, standardMonomials_map]

variable (m) in
/-- **Gröbner bases at primes and at field-valued points.** Let `S` be a set of primes of `A`. A
set `G` of polynomials over `A` specializes to a Gröbner basis of the fibre ideal of `I` at every
prime of `S` if and only if, for every ring map `φ : A →+* K` to a field whose kernel lies in `S`,
the image of `G` along `φ` is a Gröbner basis of `I.map (map φ)`. -/
theorem forall_isGroebnerBasis_map_residueField_iff (S : Set (PrimeSpectrum A))
    (G : Set (MvPolynomial σ A)) (I : Ideal (MvPolynomial σ A)) :
    (∀ p ∈ S, m.IsGroebnerBasis (map (algebraMap A p.asIdeal.ResidueField) '' G)
        (I.map (map (algebraMap A p.asIdeal.ResidueField)))) ↔
      ∀ (K : Type u) [Field K] (φ : A →+* K), ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ ∈ S →
        m.IsGroebnerBasis (map φ '' G) (I.map (map φ)) := by
  refine ⟨fun h K _ φ hφ ↦ ?_, fun h p hp ↦ h _ _ ?_⟩
  · have := RingHom.ker_isPrime φ
    exact (isGroebnerBasis_map_iff_of_ker_eq (p := RingHom.ker φ) rfl).2 (h ⟨_, this⟩ hφ)
  · have hker : (⟨_, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) = p :=
      PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField p.asIdeal)
    rwa [hker]

end MonomialOrder

namespace TauCeti.BasicCondition

variable {σ : Type*} {A : Type u} [CommRing A]

/-- **Gröbner bases on a basic condition.** A set `G` of polynomials over `A` specializes to a
Gröbner basis of the fibre ideal of `I` at every prime of the carrier of a basic condition `c` if
and only if, for every ring map `φ : A →+* K` to a field that kills the equations of `c` and not its
inequation, the image of `G` along `φ` is a Gröbner basis of `I.map (map φ)`. -/
theorem forall_mem_carrier_isGroebnerBasis_map_iff (c : BasicCondition A) (m : MonomialOrder σ)
    (G : Set (MvPolynomial σ A)) (I : Ideal (MvPolynomial σ A)) :
    (∀ p ∈ c.carrier, m.IsGroebnerBasis (map (algebraMap A p.asIdeal.ResidueField) '' G)
        (I.map (map (algebraMap A p.asIdeal.ResidueField)))) ↔
      ∀ (K : Type u) [Field K] (φ : A →+* K), (∀ x ∈ c.equations, φ x = 0) →
        φ c.inequation ≠ 0 → m.IsGroebnerBasis (map φ '' G) (I.map (map φ)) := by
  simp_rw [m.forall_isGroebnerBasis_map_residueField_iff, c.mem_carrier_ker_iff, and_imp]

end TauCeti.BasicCondition
