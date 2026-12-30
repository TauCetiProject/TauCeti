/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Map
public import TauCeti.RingTheory.MvPolynomial.Quotient.Fiber.Basic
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

Clearing denominators, the leading exponents of a fibre are those of the nonzero specializations of
the elements of the ideal itself (`MonomialOrder.notMem_standardMonomials_fiberIdeal_iff`).
-/

public section

open MvPolynomial

universe u

variable {A : Type u} [CommRing A] {σ K : Type*} [Field K]
  (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ A)) (p : PrimeSpectrum A)

namespace MonomialOrder

variable {m I p} in
/-- An exponent leads an element of the fibre of `I` at `p` exactly when it leads the nonzero
specialization of an element of `I`. -/
theorem notMem_standardMonomials_fiberIdeal_iff {b : σ →₀ ℕ} :
    b ∉ m.standardMonomials (I.fiberIdeal p) ↔
      ∃ f ∈ I, map (algebraMap A p.asIdeal.ResidueField) f ≠ 0 ∧
        m.degree (map (algebraMap A p.asIdeal.ResidueField) f) = b := by
  rw [← Set.mem_compl_iff, ← m.image_degree_eq_compl_standardMonomials]
  refine ⟨?_, fun ⟨f, hf, hf0, hfb⟩ ↦ ⟨_, ⟨I.map_mem_fiberIdeal p hf, hf0⟩, hfb⟩⟩
  rintro ⟨g, ⟨hg, hg0⟩, rfl⟩
  obtain ⟨f, hf, r, hr, hfg⟩ := I.exists_map_eq_C_mul_of_mem_fiberIdeal p hg
  have hr0 : IsUnit (algebraMap A p.asIdeal.ResidueField r) :=
    isUnit_iff_ne_zero.2 fun h ↦ hr (Ideal.algebraMap_residueField_eq_zero.1 h)
  refine ⟨f, hf, ?_, ?_⟩ <;> rw [hfg]
  · exact mul_ne_zero (C_ne_zero.2 hr0.ne_zero) hg0
  · rw [← smul_eq_C_mul, m.degree_smul_of_isRegular hr0.isRegular]

section

variable {p} {B : Type*} [CommRing B] (ψ : p.asIdeal.ResidueField →+* B)

variable {m I}

/-- A reduced basis of the fibre gives a reduced basis after extending coefficients. -/
theorem IsReducedGroebnerBasis.map_fiberIdeal [Nontrivial B]
    {G : Set (MvPolynomial σ p.asIdeal.ResidueField)}
    (h : m.IsReducedGroebnerBasis G (I.fiberIdeal p))
    {φ : A →+* B} (hφ : ψ.comp (algebraMap A p.asIdeal.ResidueField) = φ) :
    m.IsReducedGroebnerBasis (MvPolynomial.map ψ '' G) (I.map (MvPolynomial.map φ)) := by
  rw [← hφ, ← I.map_fiberIdeal]
  exact h.map ψ

/-- The reduced bases at a prime and after extending its residue field have exactly
the same leading exponents. -/
theorem IsReducedGroebnerBasis.image_degree_eq_of_fiberIdeal [Nontrivial B]
    {G : Set (MvPolynomial σ p.asIdeal.ResidueField)}
    (h : m.IsReducedGroebnerBasis G (I.fiberIdeal p))
    {φ : A →+* B} (hφ : ψ.comp (algebraMap A p.asIdeal.ResidueField) = φ)
    {H : Set (MvPolynomial σ B)} (h' : m.IsReducedGroebnerBasis H (I.map (MvPolynomial.map φ))) :
    m.degree '' H = m.degree '' G := by
  rw [← hφ, ← I.map_fiberIdeal] at h'
  exact h.image_degree_eq_of_map ψ h'

/-- Computing the normal form of a specialized polynomial commutes with extension
from the fibre, independently of the two Gröbner bases used. -/
theorem IsGroebnerBasis.normalForm_map_fiberIdeal
    {G : Set (MvPolynomial σ p.asIdeal.ResidueField)}
    (h : m.IsGroebnerBasis G (I.fiberIdeal p))
    {φ : A →+* B} (hφ : ψ.comp (algebraMap A p.asIdeal.ResidueField) = φ)
    {H : Set (MvPolynomial σ B)} (h' : m.IsGroebnerBasis H (I.map (MvPolynomial.map φ)))
    (hH : ∀ g ∈ H, g ≠ 0 → IsUnit (m.leadingCoeff g)) (f : MvPolynomial σ A) :
    h'.normalForm hH (MvPolynomial.map φ f) =
      MvPolynomial.map ψ (h.normalForm (fun _ _ ↦ m.isUnit_leadingCoeff.2)
        (MvPolynomial.map (algebraMap A p.asIdeal.ResidueField) f)) := by
  subst φ
  -- Rewrite the ideal in the basis proof and its dependent normal form together.
  revert h'
  rw [← MvPolynomial.map_map, ← I.map_fiberIdeal]
  intro h'
  exact h.normalForm_map (fun _ _ ↦ m.isUnit_leadingCoeff.2) h' hH _

end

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
  exact isGroebnerBasis_map_iff_of_field ψ

/-- A family of candidate sets works on prescribed subsets of the spectrum iff it
works at every point `φ : A →+* L` whose kernel satisfies the corresponding condition,
where the field `L` lies in the same universe as `A`. For individual points over fields
in arbitrary universes, see `isGroebnerBasis_map_iff_fiberIdeal`. -/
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
