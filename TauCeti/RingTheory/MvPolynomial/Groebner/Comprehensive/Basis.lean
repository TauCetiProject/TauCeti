/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Comprehensive.System
public import TauCeti.RingTheory.MvPolynomial.Groebner.Fiber

/-!
# Comprehensive Gröbner bases

Let `A` be a commutative ring and `I` an ideal of `A[σ]`. A *comprehensive Gröbner basis* of `I`
is a subset `G` of `I` whose image in `κ(p)[σ]` is a Gröbner basis of the fibre ideal `Iₚ`
(`Ideal.fiberIdeal`) at every prime `p` of `A`. Unlike a comprehensive Gröbner system, which
attaches a different polynomial set to each piece of a partition of `Spec A`, a comprehensive
Gröbner basis is one set of polynomials over `A` that works for all values of the parameters
simultaneously, at the price of being non-reduced in general. Equivalently, its image along every
ring map `φ : A →+* K` to a field is a Gröbner basis of the specialized ideal `I.map (map φ)`.

Finiteness of `G` is not part of the definition here, as it is not part of
`MonomialOrder.IsGroebnerBasis`. Wibmer's Definition 11 and §2.3 of the roadmap
*Comprehensive Gröbner systems and Gröbner covers* require `G` to be finite. Over a Noetherian ring
and in finitely many variables, `MonomialOrder.exists_isComprehensiveGroebnerBasis` gives a finite
`G`.

The polynomial sets of a comprehensive Gröbner system have union a comprehensive Gröbner basis:
at each prime, one branch already specializes to a Gröbner basis of the fibre ideal, and the
other polynomials specialize into the fibre ideal, so adjoining them changes nothing. Hence, over
a Noetherian ring and in finitely many variables, every ideal has a finite comprehensive Gröbner
basis, which can moreover be chosen to generate the ideal by adjoining finitely many generators.
Comprehensive Gröbner bases are stable under every change of the parameter ring `A →+* B`.

## Main definitions

* `MonomialOrder.IsComprehensiveGroebnerBasis`: `G ⊆ I` specializes to a Gröbner basis of the
  fibre ideal of `I` at every prime of `A`.

## Main statements

* `MonomialOrder.isComprehensiveGroebnerBasis_iff_forall_isGroebnerBasis_map`: comprehensive
  Gröbner bases are exactly the subsets of `I` that specialize to Gröbner bases along all ring
  maps to fields.
* `MonomialOrder.IsComprehensiveGroebnerBasis.mono`: adjoining elements of `I` to a comprehensive
  Gröbner basis gives a comprehensive Gröbner basis.
* `MonomialOrder.IsComprehensiveGroebnerBasis.map`: the image of a comprehensive Gröbner basis
  along a change of parameter ring `A →+* B` is a comprehensive Gröbner basis of the extended
  ideal.
* `MonomialOrder.GroebnerSystemBranch.isComprehensiveGroebnerBasis_iUnion_polynomials`: the union
  of the polynomial sets of a comprehensive Gröbner system is a comprehensive Gröbner basis.
* `MonomialOrder.exists_isComprehensiveGroebnerBasis`: over a Noetherian ring, in finitely many
  variables, every ideal has a finite comprehensive Gröbner basis that generates it.

## References

* Volker Weispfenning, *Comprehensive Gröbner bases*, J. Symbolic Comput. 14 (1992), 1-29.
* Michael Wibmer, *Gröbner bases for families of affine or projective schemes*, J. Symbolic
  Comput. 42 (2007), 803-834 (arXiv:math/0608019v1). Definition 11 there defines comprehensive
  Gröbner bases, as finite subsets of `I`, and the construction before Definition 12 obtains one
  from a Gröbner cover; here the polynomial sets of a disjoint comprehensive Gröbner system play
  that role.
-/

public section

universe u

open MvPolynomial

namespace MonomialOrder

variable {σ : Type*} {A : Type u} [CommRing A] {m : MonomialOrder σ}
  {G G' : Set (MvPolynomial σ A)} {I : Ideal (MvPolynomial σ A)}

variable (m) in
/-- A subset `G` of the ideal `I` of `A[σ]` is a *comprehensive Gröbner basis* of `I` if its image
in `κ(p)[σ]` is a Gröbner basis of the fibre ideal of `I` at every prime `p` of `A`.

The set `G` is not required to be finite, unlike in Wibmer's Definition 11; for the existence of a
finite `G` see `MonomialOrder.exists_isComprehensiveGroebnerBasis`. -/
def IsComprehensiveGroebnerBasis (G : Set (MvPolynomial σ A)) (I : Ideal (MvPolynomial σ A)) :
    Prop :=
  G ⊆ I ∧ ∀ p : PrimeSpectrum A,
    m.IsGroebnerBasis (map (algebraMap A p.asIdeal.ResidueField) '' G) (I.fiberIdeal p)

/-- Unfolds `MonomialOrder.IsComprehensiveGroebnerBasis`. -/
theorem isComprehensiveGroebnerBasis_iff :
    m.IsComprehensiveGroebnerBasis G I ↔ G ⊆ I ∧ ∀ p : PrimeSpectrum A,
      m.IsGroebnerBasis (map (algebraMap A p.asIdeal.ResidueField) '' G) (I.fiberIdeal p) :=
  (Iff.rfl)

/-- A comprehensive Gröbner basis of `I` is contained in `I`. -/
theorem IsComprehensiveGroebnerBasis.subset (h : m.IsComprehensiveGroebnerBasis G I) : G ⊆ I :=
  h.1

/-- A comprehensive Gröbner basis of `I` specializes to a Gröbner basis of the fibre ideal of `I`
at every prime. -/
theorem IsComprehensiveGroebnerBasis.isGroebnerBasis_fiberIdeal
    (h : m.IsComprehensiveGroebnerBasis G I) (p : PrimeSpectrum A) :
    m.IsGroebnerBasis (map (algebraMap A p.asIdeal.ResidueField) '' G) (I.fiberIdeal p) :=
  h.2 p

/-- **Comprehensive Gröbner bases at field-valued points.** The image of a comprehensive Gröbner
basis of `I` along any ring map `φ : A →+* K` to a field is a Gröbner basis of the specialized
ideal `I.map (map φ)`. -/
theorem IsComprehensiveGroebnerBasis.isGroebnerBasis_map {K : Type*} [Field K]
    (h : m.IsComprehensiveGroebnerBasis G I) (φ : A →+* K) :
    m.IsGroebnerBasis (map φ '' G) (I.map (map φ)) :=
  (m.isGroebnerBasis_map_iff_fiberIdeal I ⟨_, RingHom.ker_isPrime φ⟩ G φ rfl).2
    (h.isGroebnerBasis_fiberIdeal _)

/-- A subset `G` of `I` is a comprehensive Gröbner basis of `I` if and only if its image along
every ring map `φ : A →+* K` to a field is a Gröbner basis of `I.map (map φ)`. It suffices to test
fields in the universe of `A`; by `MonomialOrder.IsComprehensiveGroebnerBasis.isGroebnerBasis_map`
the conclusion then holds for fields in every universe. -/
theorem isComprehensiveGroebnerBasis_iff_forall_isGroebnerBasis_map :
    m.IsComprehensiveGroebnerBasis G I ↔ G ⊆ I ∧
      ∀ (K : Type u) [Field K] (φ : A →+* K), m.IsGroebnerBasis (map φ '' G) (I.map (map φ)) :=
  -- The case of the constant family `G` on `Set.univ` in
  -- `MonomialOrder.forall_isGroebnerBasis_fiberIdeal_iff`.
  isComprehensiveGroebnerBasis_iff.trans (and_congr_right fun _ ↦ by
    simpa using m.forall_isGroebnerBasis_fiberIdeal_iff I (fun _ : Unit ↦ Set.univ) (fun _ ↦ G))

/-- **Adjoining elements of the ideal.** If `G` is a comprehensive Gröbner basis of `I` and
`G ⊆ G' ⊆ I`, then `G'` is a comprehensive Gröbner basis of `I`. -/
theorem IsComprehensiveGroebnerBasis.mono (h : m.IsComprehensiveGroebnerBasis G I)
    (hGG' : G ⊆ G') (hG'I : G' ⊆ I) : m.IsComprehensiveGroebnerBasis G' I :=
  ⟨hG'I, fun p ↦ (h.isGroebnerBasis_fiberIdeal p).mono (Set.image_mono hGG')
    (Set.image_subset_iff.2 fun _ hg ↦ I.map_mem_fiberIdeal p (hG'I hg))⟩

/-- **Change of parameter ring.** Let `φ : A →+* B` be a ring map. If `G` is a comprehensive
Gröbner basis of `I`, then its coefficientwise image `map φ '' G` is a comprehensive Gröbner basis
of the extended ideal `I.map (map φ)` of `B[σ]`. -/
theorem IsComprehensiveGroebnerBasis.map {B : Type*} [CommRing B]
    (h : m.IsComprehensiveGroebnerBasis G I) (φ : A →+* B) :
    m.IsComprehensiveGroebnerBasis (map φ '' G) (I.map (map φ)) := by
  refine ⟨Set.image_subset_iff.2 fun g hg ↦ Ideal.mem_map_of_mem _ (h.subset hg), fun q ↦ ?_⟩
  -- The fibre at `q` is the specialization of `I` along the composite `A →+* B →+* κ(q)`.
  have hG : MvPolynomial.map (algebraMap B q.asIdeal.ResidueField) '' (MvPolynomial.map φ '' G) =
      MvPolynomial.map ((algebraMap B q.asIdeal.ResidueField).comp φ) '' G := by
    simp only [Set.image_image, MvPolynomial.map_map]
  have hI : (I.map (MvPolynomial.map φ)).fiberIdeal q =
      I.map (MvPolynomial.map ((algebraMap B q.asIdeal.ResidueField).comp φ)) := by
    rw [Ideal.fiberIdeal_def, Ideal.map_map]
    exact congrArg (I.map ·) (RingHom.ext fun f ↦ MvPolynomial.map_map _ _ f)
  rw [hG, hI]
  exact h.isGroebnerBasis_map _

/-- **Comprehensive Gröbner bases from comprehensive Gröbner systems.** If the conditions of a
family of branches for `I` cover `Spec A`, then the union of their polynomial sets is a
comprehensive Gröbner basis of `I`. -/
theorem GroebnerSystemBranch.isComprehensiveGroebnerBasis_iUnion_polynomials {ι : Type*}
    {b : ι → GroebnerSystemBranch m I} (hb : ∀ p, ∃ i, p ∈ (b i).condition.carrier) :
    m.IsComprehensiveGroebnerBasis (⋃ i, ((b i).polynomials : Set (MvPolynomial σ A))) I := by
  have hsub : (⋃ i, ((b i).polynomials : Set (MvPolynomial σ A))) ⊆ I :=
    Set.iUnion_subset fun i ↦ (b i).polynomials_subset
  refine ⟨hsub, fun p ↦ ?_⟩
  obtain ⟨i, hi⟩ := hb p
  exact ((b i).isGroebnerBasis_fiberIdeal p hi).mono (Set.image_mono (Set.subset_iUnion_of_subset i
    subset_rfl)) (Set.image_subset_iff.2 fun _ hg ↦ I.map_mem_fiberIdeal p (hsub hg))

variable (m I) in
/-- **Existence of comprehensive Gröbner bases.** Let `A` be a Noetherian ring and `I` an ideal of
`A[σ]` with `σ` finite. Then `I` has a finite comprehensive Gröbner basis that generates `I`. -/
theorem exists_isComprehensiveGroebnerBasis [IsNoetherianRing A] [Finite σ] :
    ∃ G : Finset (MvPolynomial σ A),
      m.IsComprehensiveGroebnerBasis G I ∧ Ideal.span (G : Set (MvPolynomial σ A)) = I := by
  classical
  obtain ⟨n, b, hcov, -⟩ := GroebnerSystemBranch.exists_disjoint_system m I
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  -- Adjoin generators of `I` to the polynomials of a comprehensive Gröbner system.
  set G₀ := Finset.univ.biUnion fun i ↦ (b i).polynomials
  have hG₀ : (G₀ : Set (MvPolynomial σ A)) = ⋃ i, ((b i).polynomials : Set _) := by simp [G₀]
  have hG₀I := (GroebnerSystemBranch.isComprehensiveGroebnerBasis_iUnion_polynomials hcov)
  rw [← hG₀] at hG₀I
  have hGI : ((G₀ ∪ S : Finset _) : Set (MvPolynomial σ A)) ⊆ I := by
    rw [Finset.coe_union]
    exact Set.union_subset hG₀I.subset (hS ▸ Ideal.subset_span)
  refine ⟨G₀ ∪ S, hG₀I.mono (by simp) hGI, le_antisymm (Ideal.span_le.2 hGI) ?_⟩
  calc I = Ideal.span S := hS.symm
    _ ≤ _ := Ideal.span_mono (by simp)

end MonomialOrder
