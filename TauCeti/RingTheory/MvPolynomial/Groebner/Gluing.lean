/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Map
public import TauCeti.RingTheory.MvPolynomial.Localization.Gluing
import TauCeti.Algebra.MvPolynomial.Map

/-!
# Gröbner bases on a cover of the coefficient ring by basic opens

Let `(fᵢ)` be a family generating the unit ideal of a commutative ring `R`, so that the basic
open subsets `D(fᵢ)` cover `Spec R`, let `Sᵢ` be the localization `R[1/fᵢ]` and let `I` be an
ideal of `R[σ]`. Being a Gröbner basis can be tested on this cover, and reduced monic Gröbner
bases given on the members of the cover glue as long as their leading exponents agree.

* `MonomialOrder.isGroebnerBasis_of_span_eq_top`: a set of polynomials over `R` whose nonzero
  members have leading coefficients that are not zero divisors is a Gröbner basis of `I` as soon
  as its image over each `Sᵢ` is a Gröbner basis of the extension of `I`.
* `MonomialOrder.isReducedGroebnerBasis_of_span_eq_top`: likewise for reduced monic Gröbner
  bases when `R` is nontrivial, testing only the nonzero `Sᵢ`.
* `MonomialOrder.exists_isReducedGroebnerBasis_of_span_eq_top`: if the extension of `I` to
  each nonzero `Sᵢ[σ]` has a reduced monic Gröbner basis, with the same leading exponents over all
  nonzero `Sᵢ`, then `I` has a reduced monic Gröbner basis whose images over the nonzero `Sᵢ` are
  the given ones. By `MonomialOrder.IsReducedGroebnerBasis.eq` it is the only reduced monic
  Gröbner basis of `I`.

The tests use the localness of ideal membership and of equality in `R`
(`MvPolynomial.mem_of_forall_map_mem_map_away` and `IsLocalization.Away.eq_of_span_eq_top`): a
nonzero coefficient of a polynomial over `R` stays nonzero over some `Sᵢ`, and a leading
coefficient that is not a zero divisor stays nonzero over every nonzero `Sᵢ`. For the gluing, the
members of the given bases with a prescribed leading exponent agree over the overlaps
`R[1/(fᵢfⱼ)]` by uniqueness of reduced bases, so they glue to a polynomial over `R`
(`MvPolynomial.existsUnique_map_eq_of_span_eq_top`) whose monicity and leading exponent are read
off locally (`MonomialOrder.monic_and_degree_eq_of_span_eq_top`).

The condition on leading coefficients and the agreement of leading exponents cannot be dropped.
Over `R = k × k` with `f = (e₁, e₂)` the idempotents, so that `S₁ = S₂ = k`, take a monomial order
with `X₁ < X₀`, such as the lexicographic order. The polynomial `g = e₁ X₀ + e₂ X₁` has leading
term `e₁ X₀`, whose coefficient is a zero divisor. It maps to the reduced basis `{X₀}` of `(X₀)`
over `S₁` and to the reduced basis `{X₁}` of `(X₁)` over `S₂`, yet `{g}` is not a Gröbner basis of
the ideal it generates, since that ideal contains `e₂ g = e₂ X₁`, whose leading monomial `X₁` is
not divisible by `X₀`, and no reduced monic Gröbner basis of this ideal exists.
Conversely, the images of a reduced monic Gröbner basis of `I` over the nonzero `Sᵢ` all have its
leading exponents (`MonomialOrder.IsReducedGroebnerBasis.image_degree_eq_of_map`). So reduced
bases given on the nonzero members of the cover come from a reduced basis over `R` exactly when
their leading exponents agree, as they do over a stratum of the parameter space on which the
leading exponents of the fibres are constant.

## References

* Michael Wibmer, *Gröbner bases for families of affine or projective schemes*, J. Symbolic
  Comput. 42 (2007), 803-834 (arXiv:math/0608019v1), Definition 1 and Theorems 2-3: reduced
  Gröbner bases with coefficients in the ring of regular functions on a locally closed subset of
  the parameter space, and their uniqueness and restriction.
-/

public section

namespace MonomialOrder

open MvPolynomial

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ} {ι : Type*} {f : ι → R}
  {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
  [∀ i, IsLocalization.Away (f i) (S i)] {I : Ideal (MvPolynomial σ R)}

/-- **Gröbner bases are local on the coefficients.** Let `(fᵢ)` generate the unit ideal of `R`
and let `Sᵢ = R[1/fᵢ]`. A set `G` of polynomials over `R` whose nonzero members have leading
coefficients that are not zero divisors is a Gröbner basis of an ideal `I` as soon as its image
over each `Sᵢ` is a Gröbner basis of the extension of `I` to `Sᵢ[σ]`. -/
theorem isGroebnerBasis_of_span_eq_top (hf : Ideal.span (Set.range f) = ⊤)
    {G : Set (MvPolynomial σ R)} (hG : ∀ g ∈ G, g ≠ 0 → m.leadingCoeff g ∈ nonZeroDivisors R)
    (h : ∀ i, m.IsGroebnerBasis (map (algebraMap R (S i)) '' G)
      (I.map (map (algebraMap R (S i))))) :
    m.IsGroebnerBasis G I := by
  have hGI : G ⊆ I := fun g hg ↦
    mem_of_forall_map_mem_map_away hf fun i ↦ (h i).subset ⟨g, hg, rfl⟩
  refine .mk hGI (le_antisymm ?_ (Ideal.span_mono (Set.image_mono hGI)))
  rw [Ideal.span_le, Set.image_subset_iff]
  -- The leading term of `p ∈ I` is checked over each `Sᵢ`, where it vanishes or stays the leading
  -- term of the image of `p`; the leading terms of members of `G` are preserved.
  intro p hp
  rw [Set.mem_preimage, SetLike.mem_coe]
  refine mem_of_forall_map_mem_map_away (S := S) hf fun i ↦ ?_
  by_cases hi : algebraMap R (S i) (m.leadingCoeff p) = 0
  · rw [leadingTerm, map_monomial, hi, monomial_zero]
    exact zero_mem _
  have : Nontrivial (S i) := nontrivial_of_ne _ _ hi
  rw [← m.leadingTerm_map_of_leadingCoeff_ne_zero _ hi, Ideal.map_span]
  have hlt : m.leadingTerm (map (algebraMap R (S i)) p) ∈
      Ideal.span (m.leadingTerm '' (map (algebraMap R (S i)) '' G)) := by
    rw [← (h i).span_leadingTerm_image]
    exact Ideal.subset_span ⟨_, Ideal.mem_map_of_mem _ hp, rfl⟩
  refine Ideal.span_mono ?_ hlt
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  refine ⟨m.leadingTerm g, ⟨g, hg, rfl⟩, ?_⟩
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  exact (m.leadingTerm_map_of_leadingCoeff_ne_zero _ (nonZeroDivisors.ne_zero
    (IsLocalization.map_nonZeroDivisors_le (.powers (f i)) (S i) ⟨_, hG g hg hg0, rfl⟩))).symm

/-- **Reduced Gröbner bases are local on the coefficients.** Let `(fᵢ)` generate the unit ideal
of a nontrivial ring `R` and let `Sᵢ = R[1/fᵢ]`. A set `G` of polynomials over `R` whose leading
coefficients are not zero divisors is a reduced monic Gröbner basis of an ideal `I` as soon as
its image over each nonzero `Sᵢ` is a reduced monic Gröbner basis of the extension of `I` to
`Sᵢ[σ]`. -/
theorem isReducedGroebnerBasis_of_span_eq_top [Nontrivial R] (hf : Ideal.span (Set.range f) = ⊤)
    {G : Set (MvPolynomial σ R)} (hG : ∀ g ∈ G, m.leadingCoeff g ∈ nonZeroDivisors R)
    (h : ∀ i, Nontrivial (S i) → m.IsReducedGroebnerBasis (map (algebraMap R (S i)) '' G)
      (I.map (map (algebraMap R (S i))))) :
    m.IsReducedGroebnerBasis G I := by
  -- A nonzero element of `R` stays nonzero over some `Sᵢ`.
  have hne {a : R} (ha : a ≠ 0) : ∃ i, algebraMap R (S i) a ≠ 0 := by
    by_contra! h'
    exact ha (IsLocalization.Away.eq_zero_of_span_eq_top hf h')
  -- The leading coefficient of a member of `G` is `1` over each nonzero `Sᵢ`, hence over `R`.
  have hmonic {g : MvPolynomial σ R} (hg : g ∈ G) : m.Monic g := by
    refine IsLocalization.Away.eq_of_span_eq_top (S := S) hf fun i ↦ ?_
    rcases subsingleton_or_nontrivial (S i) with hS | hS
    · exact Subsingleton.elim _ _
    rw [map_one, ← m.leadingCoeff_map_of_leadingCoeff_ne_zero _ (nonZeroDivisors.ne_zero
      (IsLocalization.map_nonZeroDivisors_le (.powers (f i)) (S i) ⟨_, hG g hg, rfl⟩))]
    exact (h i hS).monic _ ⟨g, hg, rfl⟩
  have hdeg {i : ι} (_ : Nontrivial (S i)) {g : MvPolynomial σ R} (hg : g ∈ G) :
      m.degree (map (algebraMap R (S i)) g) = m.degree g :=
    m.degree_map_of_isUnit_leadingCoeff _ (hmonic hg).isUnit_leadingCoeff
  -- Members of `G` with the same leading exponent agree over each nonzero `Sᵢ`, where they are
  -- members of a reduced basis, so they agree coefficientwise.
  have hinj {g g' : MvPolynomial σ R} (hg : g ∈ G) (hg' : g' ∈ G)
      (hgg' : m.degree g' = m.degree g) : g' = g := by
    ext d
    refine IsLocalization.Away.eq_of_span_eq_top (S := S) hf fun i ↦ ?_
    rcases subsingleton_or_nontrivial (S i) with hS | hS
    · exact Subsingleton.elim _ _
    rw [← coeff_map, ← coeff_map, (h i hS).eq_of_degree_le ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
      (by rw [hdeg hS hg, hdeg hS hg', hgg'])]
  refine ⟨isGroebnerBasis_of_span_eq_top (S := S) hf (fun g hg _ ↦ hG g hg) fun i ↦ ?_,
    fun g hg ↦ (hmonic hg).ne_zero, fun g hg ↦ hmonic hg, ?_⟩
  · rcases subsingleton_or_nontrivial (S i) with hS | hS
    · -- Over the zero ring every subset of an ideal is a Gröbner basis.
      exact .mk (fun p _ ↦ Subsingleton.elim p 0 ▸ zero_mem _) (Subsingleton.elim _ _)
    · exact (h i hS).isGroebnerBasis
  · -- A nonzero coefficient of `g` survives over some `Sᵢ`, where `g` and `g'` stay distinct.
    intro g hg c hc g' hg' hgg' hle
    obtain ⟨i, hi⟩ := hne (mem_support_iff.1 hc)
    have hS : Nontrivial (S i) := nontrivial_of_ne _ _ hi
    refine (h i hS).not_degree_le _ ⟨g, hg, rfl⟩ c (by rwa [mem_support_iff, coeff_map]) _
      ⟨g', hg', rfl⟩ (fun heq ↦ hgg' (hinj hg hg' ?_)) (by rwa [hdeg hS hg'])
    rw [← hdeg hS hg', heq, hdeg hS hg]

/-- The members with a given leading exponent `e` of reduced monic Gröbner bases `Gᵢ` of the
extensions of `I` to the nonzero `Sᵢ[σ]` glue to a polynomial over `R`, provided `e` is a leading
exponent of `Gᵢ` over every nonzero `Sᵢ`. They agree over the overlaps `R[1/(fᵢfⱼ)]` by uniqueness
of reduced bases. -/
private theorem exists_forall_map_mem_of_span_eq_top (hf : Ideal.span (Set.range f) = ⊤)
    {G : ∀ i, Set (MvPolynomial σ (S i))}
    (hG : ∀ i, Nontrivial (S i) →
      m.IsReducedGroebnerBasis (G i) (I.map (map (algebraMap R (S i)))))
    {e : σ →₀ ℕ} (he : ∀ i, Nontrivial (S i) → e ∈ m.degree '' G i) :
    ∃ q : MvPolynomial σ R, ∀ i, Nontrivial (S i) →
      map (algebraMap R (S i)) q ∈ G i ∧ m.degree (map (algebraMap R (S i)) q) = e := by
  -- `sel i` is the member of `Gᵢ` with leading exponent `e` when `Sᵢ` is nonzero.
  choose! sel hsel using he
  let ρl (i j : ι) : S i →+* Localization.Away (f i * f j) :=
    IsLocalization.Away.awayToAwayRight (f i) (f j)
  let ρr (i j : ι) : S j →+* Localization.Away (f i * f j) :=
    IsLocalization.Away.awayToAwayLeft (f j) (f i)
  have hρl (i j : ι) (r : R) : ρl i j (algebraMap R (S i) r) = algebraMap R _ r :=
    IsLocalization.Away.awayToAwayRight_eq _ _ _
  have hρr (i j : ι) (r : R) : ρr i j (algebraMap R (S j) r) = algebraMap R _ r :=
    IsLocalization.Away.awayToAwayLeft_eq _ _ _
  -- Both `Sᵢ[σ]` and `Sⱼ[σ]` extend `I` to the same ideal of `R[1/(fᵢfⱼ)][σ]`.
  have hext (i j k : ι) (ρ : S k →+* Localization.Away (f i * f j))
      (hρ : ∀ r, ρ (algebraMap R (S k) r) = algebraMap R _ r) :
      (I.map (map (algebraMap R (S k)))).map (map ρ) = I.map (map (algebraMap R _)) := by
    rw [Ideal.map_map]
    exact congrArg (I.map ·) (RingHom.ext (map_map_of_comp_eq (RingHom.ext hρ)))
  have hcompat (i j : ι) : map (ρl i j) (sel i) = map (ρr i j) (sel j) := by
    rcases subsingleton_or_nontrivial (Localization.Away (f i * f j)) with hT | hT
    · exact Subsingleton.elim _ _
    have hi : Nontrivial (S i) := (ρl i j).domain_nontrivial
    have hj : Nontrivial (S j) := (ρr i j).domain_nontrivial
    exact (hG i hi).map_eq_map_of_degree_eq (hG j hj)
      ((hext i j i _ (hρl i j)).trans (hext i j j _ (hρr i j)).symm) (hsel i hi).1
      (hsel j hj).1 ((hsel i hi).2.trans (hsel j hj).2.symm)
  obtain ⟨q, hq, -⟩ := existsUnique_map_eq_of_span_eq_top hf hρl hρr sel hcompat
  exact ⟨q, fun i hS ↦ hq i ▸ hsel i hS⟩

/-- **Gluing reduced Gröbner bases.** Let `(fᵢ)` generate the unit ideal of `R` and let
`Sᵢ = R[1/fᵢ]`. Suppose that for each nonzero `Sᵢ` the extension of an ideal `I` of `R[σ]` to
`Sᵢ[σ]` has a reduced monic Gröbner basis `Gᵢ`, and that all nonzero `Sᵢ` give the same set `E` of
leading exponents. Then `I` has a reduced monic Gröbner basis whose image over each nonzero `Sᵢ`
is `Gᵢ`. -/
theorem exists_isReducedGroebnerBasis_of_span_eq_top (hf : Ideal.span (Set.range f) = ⊤)
    {G : ∀ i, Set (MvPolynomial σ (S i))}
    (hG : ∀ i, Nontrivial (S i) →
      m.IsReducedGroebnerBasis (G i) (I.map (map (algebraMap R (S i)))))
    {E : Set (σ →₀ ℕ)} (hE : ∀ i, Nontrivial (S i) → m.degree '' G i = E) :
    ∃ H : Set (MvPolynomial σ R), m.IsReducedGroebnerBasis H I ∧
      ∀ i, Nontrivial (S i) → map (algebraMap R (S i)) '' H = G i := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨∅, Subsingleton.elim ⊥ I ▸ isReducedGroebnerBasis_empty m,
      fun i _ ↦ absurd (algebraMap R (S i)).domain_nontrivial (not_nontrivial R)⟩
  -- For each `e ∈ E`, glue the members of the `Gᵢ` with leading exponent `e` to `q e`.
  choose! q hq using fun e (he : e ∈ E) ↦
    exists_forall_map_mem_of_span_eq_top (e := e) hf hG fun i hS ↦ hE i hS ▸ he
  -- Over a nonzero `Sᵢ` the image of `{q e | e ∈ E}` is `Gᵢ`.
  have himage (i : ι) (hS : Nontrivial (S i)) : map (algebraMap R (S i)) '' (q '' E) = G i := by
    rw [Set.image_image]
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun e he ↦ (hq e he i hS).1) fun g hg ↦ ?_
    have he : m.degree g ∈ E := hE i hS ▸ ⟨g, hg, rfl⟩
    exact ⟨m.degree g, he,
      (hG i hS).eq_of_degree_eq (hG i hS) (hq _ he i hS).1 hg (hq _ he i hS).2⟩
  refine ⟨q '' E, isReducedGroebnerBasis_of_span_eq_top hf ?_
    fun i hS ↦ himage i hS ▸ hG i hS, himage⟩
  rintro _ ⟨e, he, rfl⟩
  have hmonic := (monic_and_degree_eq_of_span_eq_top hf fun i hS ↦
    ⟨(hG i hS).monic _ (hq e he i hS).1, (hq e he i hS).2⟩).1
  exact hmonic.isUnit_leadingCoeff.mem_nonZeroDivisors

end MonomialOrder
