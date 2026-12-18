/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import TauCeti.RingTheory.MvPolynomial.Groebner.Map
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Gröbner bases under field-valued specialization

For a polynomial ideal over a parameter ring, the fibre at a prime is the extension
to its residue field, as in the introduction to Michael Wibmer, *Gröbner bases for
families of affine or projective schemes* (arXiv:math/0608019v1).

The coefficient extension results of `Groebner.Map` compare this fibre with any
field-valued specialization having that kernel. In particular a candidate set may
be tested over residue fields alone, even when the choice of candidates depends
on parameter conditions. No finiteness assumption on the variables is needed.
-/

public section

open MvPolynomial

universe u

variable {A : Type u} [CommRing A] {σ K : Type*} [Field K]
  (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ A)) (p : PrimeSpectrum A)

namespace Ideal

/-- The extension of a polynomial ideal to the residue field at a parameter prime. -/
noncomputable def fiberIdeal : Ideal (MvPolynomial σ p.asIdeal.ResidueField) :=
  I.map (MvPolynomial.map (algebraMap A p.asIdeal.ResidueField))

theorem fiberIdeal_def :
    I.fiberIdeal p = I.map (MvPolynomial.map (algebraMap A p.asIdeal.ResidueField)) := (rfl)

/-- Specializing a generating set gives generators of the fibre. -/
theorem fiberIdeal_span (G : Set (MvPolynomial σ A)) :
    (span G).fiberIdeal p =
      span (MvPolynomial.map (algebraMap A p.asIdeal.ResidueField) '' G) := by
  rw [fiberIdeal_def, map_span]

/-- Extending the fibre along a residue-field map specializes the original ideal
along the composite coefficient map. -/
@[simp]
theorem map_fiberIdeal {B : Type*} [CommRing B] (ψ : p.asIdeal.ResidueField →+* B) :
    (I.fiberIdeal p).map (MvPolynomial.map ψ) =
      I.map (MvPolynomial.map (ψ.comp (algebraMap A p.asIdeal.ResidueField))) := by
  rw [fiberIdeal_def, Ideal.map_map]
  exact congrArg (fun f ↦ I.map f) (RingHom.ext fun _ ↦ MvPolynomial.map_map _ _ _)

end Ideal

namespace MonomialOrder

/-- Leading exponents of all nonzero polynomials in the fibre, including multiples
of the leading monomials of a reduced basis. -/
noncomputable def fiberLeadingExponents : Set (σ →₀ ℕ) :=
  m.degree '' {f | f ∈ I.fiberIdeal p ∧ f ≠ 0}

theorem fiberLeadingExponents_def :
    m.fiberLeadingExponents I p = m.degree '' {f | f ∈ I.fiberIdeal p ∧ f ≠ 0} := (rfl)

theorem mem_fiberLeadingExponents_iff {d : σ →₀ ℕ} :
    d ∈ m.fiberLeadingExponents I p ↔ ∃ f ∈ I.fiberIdeal p, f ≠ 0 ∧ m.degree f = d := by
  simp [fiberLeadingExponents, and_assoc]

/-- The exponents in a fibre are precisely the nonstandard monomials. -/
theorem fiberLeadingExponents_eq_compl_standardMonomials :
    m.fiberLeadingExponents I p = (m.standardMonomials (I.fiberIdeal p))ᶜ := by
  ext d
  rw [mem_fiberLeadingExponents_iff, Set.mem_compl_iff, mem_standardMonomials_iff]
  constructor
  · rintro ⟨f, hf, hf₀, rfl⟩ h
    exact h f hf hf₀ le_rfl
  · intro h
    push Not at h
    obtain ⟨f, hf, hf₀, hle⟩ := h
    obtain ⟨a, rfl⟩ := exists_add_of_le hle
    have ha : monomial a (1 : p.asIdeal.ResidueField) ≠ 0 := by simp
    refine ⟨_, Ideal.mul_mem_right _ _ hf, mul_ne_zero hf₀ ha, ?_⟩
    classical
    simp [m.degree_mul hf₀ ha, m.degree_monomial]

/-- Divisibility by a fibre leading monomial implies membership in the same set. -/
theorem isUpperSet_fiberLeadingExponents : IsUpperSet (m.fiberLeadingExponents I p) := by
  rw [fiberLeadingExponents_eq_compl_standardMonomials]
  exact (m.isLowerSet_standardMonomials _).compl

section

variable {p} {B : Type*} [CommRing B] [Nontrivial B] (ψ : p.asIdeal.ResidueField →+* B)

/-- Extending the residue field preserves the complement of the standard monomials. -/
theorem compl_standardMonomials_map_eq_fiberLeadingExponents
    {φ : A →+* B} (hφ : ψ.comp (algebraMap A p.asIdeal.ResidueField) = φ) :
    (m.standardMonomials (I.map (MvPolynomial.map φ)))ᶜ = m.fiberLeadingExponents I p := by
  rw [← hφ, ← I.map_fiberIdeal, standardMonomials_map,
    fiberLeadingExponents_eq_compl_standardMonomials]

variable {m I}

/-- A reduced basis of the fibre gives a reduced basis after extending coefficients. -/
theorem IsReducedGroebnerBasis.map_fiberIdeal
    {G : Set (MvPolynomial σ p.asIdeal.ResidueField)}
    (h : m.IsReducedGroebnerBasis G (I.fiberIdeal p))
    {φ : A →+* B} (hφ : ψ.comp (algebraMap A p.asIdeal.ResidueField) = φ) :
    m.IsReducedGroebnerBasis (MvPolynomial.map ψ '' G) (I.map (MvPolynomial.map φ)) := by
  rw [← hφ, ← I.map_fiberIdeal]
  exact h.map ψ.injective

/-- The reduced bases at a prime and after extending its residue field have exactly
the same leading exponents. -/
theorem IsReducedGroebnerBasis.image_degree_eq_of_fiberIdeal
    {G : Set (MvPolynomial σ p.asIdeal.ResidueField)}
    (h : m.IsReducedGroebnerBasis G (I.fiberIdeal p))
    {φ : A →+* B} (hφ : ψ.comp (algebraMap A p.asIdeal.ResidueField) = φ)
    {H : Set (MvPolynomial σ B)} (h' : m.IsReducedGroebnerBasis H (I.map (MvPolynomial.map φ))) :
    m.degree '' H = m.degree '' G := by
  rw [h'.eq (h.map_fiberIdeal ψ hφ)]
  simp only [Set.image_image, m.degree_map_of_injective ψ.injective]

end

variable {m I p} (ψ : p.asIdeal.ResidueField →+* K)

/-- Computing the normal form of a specialized polynomial commutes with extension
from the fibre, independently of the two Gröbner bases used. -/
theorem IsGroebnerBasis.normalForm_map_fiberIdeal
    {G : Set (MvPolynomial σ p.asIdeal.ResidueField)}
    (h : m.IsGroebnerBasis G (I.fiberIdeal p))
    {φ : A →+* K} (hφ : ψ.comp (algebraMap A p.asIdeal.ResidueField) = φ)
    {H : Set (MvPolynomial σ K)} (h' : m.IsGroebnerBasis H (I.map (MvPolynomial.map φ)))
    (f : MvPolynomial σ A) :
    h'.normalForm (fun _ _ ↦ m.isUnit_leadingCoeff.2) (MvPolynomial.map φ f) =
      MvPolynomial.map ψ (h.normalForm (fun _ _ ↦ m.isUnit_leadingCoeff.2)
        (MvPolynomial.map (algebraMap A p.asIdeal.ResidueField) f)) := by
  subst φ
  -- Rewrite the ideal in the basis proof and its dependent normal form together.
  revert h'
  rw [← MvPolynomial.map_map, ← I.map_fiberIdeal]
  intro h'
  exact h.normalForm_map ψ.injective (fun _ _ ↦ m.isUnit_leadingCoeff.2) h'
    (fun _ _ ↦ m.isUnit_leadingCoeff.2) _

variable (m I p)

/-- A candidate set specializes to a Gröbner basis at a field-valued point exactly
when it does so at the corresponding prime. Candidates need not belong to the
original ideal, since membership itself descends along a field extension. -/
theorem isGroebnerBasis_map_iff_fiberIdeal (G : Set (MvPolynomial σ A))
    (φ : A →+* K) (hp : RingHom.ker φ = p.asIdeal) :
    m.IsGroebnerBasis (MvPolynomial.map φ '' G) (I.map (MvPolynomial.map φ)) ↔
      m.IsGroebnerBasis (MvPolynomial.map (algebraMap A p.asIdeal.ResidueField) '' G)
        (I.fiberIdeal p) := by
  let := φ.toAlgebra
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower (F := K) p.asIdeal
    (by rw [RingHom.algebraMap_toAlgebra, hp])
  let ψ := algebraMap p.asIdeal.ResidueField K
  have he : ψ.comp (algebraMap A p.asIdeal.ResidueField) = φ :=
    (IsScalarTower.algebraMap_eq A p.asIdeal.ResidueField K).symm.trans φ.algebraMap_toAlgebra
  let S := MvPolynomial.map (algebraMap A p.asIdeal.ResidueField) '' G
  have him : MvPolynomial.map ψ '' S = MvPolynomial.map φ '' G := by
    simp only [S, Set.image_image, MvPolynomial.map_map, he]
  rw [← him, ← he, ← I.map_fiberIdeal]
  have hu : ∀ g ∈ S, g ≠ 0 → IsUnit (m.leadingCoeff g) := fun _ _ ↦ m.isUnit_leadingCoeff.2
  refine ⟨fun h ↦ (isGroebnerBasis_map_iff ψ.injective hu ?_).mp h,
    fun h ↦ h.map ψ.injective hu⟩
  rw [← (isGroebnerBasis_self (m := m) (I.fiberIdeal p)).comap_map_eq ψ.injective
    (fun _ _ ↦ m.isUnit_leadingCoeff.2)]
  exact fun _ hg ↦ h.subset (Set.mem_image_of_mem _ hg)

/-- A family of candidate sets works on prescribed subsets of the spectrum iff it
works for every field-valued point whose kernel satisfies the same condition.
For the converse it suffices to test fields in the universe of the parameter ring. -/
theorem forall_isGroebnerBasis_fiberIdeal_iff {ι : Type*}
    (U : ι → Set (PrimeSpectrum A)) (G : ι → Set (MvPolynomial σ A)) :
    (∀ i, ∀ q ∈ U i, m.IsGroebnerBasis
      (MvPolynomial.map (algebraMap A q.asIdeal.ResidueField) '' G i) (I.fiberIdeal q)) ↔
    ∀ (L : Type u) [Field L] (φ : A →+* L) (i : ι),
      (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum A) ∈ U i →
        m.IsGroebnerBasis (MvPolynomial.map φ '' G i) (I.map (MvPolynomial.map φ)) := by
  constructor
  · intro h L _ φ i hi
    exact (m.isGroebnerBasis_map_iff_fiberIdeal I _ (G i) φ rfl).mpr (h i _ hi)
  · intro h i q hq
    refine (m.isGroebnerBasis_map_iff_fiberIdeal I q (G i) _
      q.asIdeal.ker_algebraMap_residueField).mp (h _ _ i ?_)
    simpa using hq

end MonomialOrder
