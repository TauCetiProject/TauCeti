/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced.Basic

/-!
# Gröbner bases under a change of coefficients

Let `m` be a monomial order on `σ →₀ ℕ` and let `φ : R →+* S` be a ring homomorphism, for
instance a field extension `k → K` or a reduction `ℤ → 𝔽_p`. Let `G` be a Gröbner basis of an
ideal `I` of `R[σ]` whose nonzero members have unit leading coefficients, for instance a monic
Gröbner basis. The image of a unit is a unit, which is nonzero when `S` is nontrivial, so the
coefficient map `MvPolynomial.map φ` preserves the leading monomials and leading terms of the
nonzero members of `G`, although it may shrink the support of every other polynomial.

The image `map φ '' G` is a Gröbner basis of the extended ideal `I.map (map φ)`, for every `φ`.
The proof extends the standard-monomial basis of `R[σ] ⧸ I` along `φ`: the `S`-linear map on
`S[σ]` sending `X^a` to the image of the normal form of `X^a` modulo `I` kills the extended
ideal and fixes the polynomials supported on the standard monomials of `I`, so no nonzero
element of the extended ideal is supported on standard monomials. A remainder on division by
`map φ '' G` is supported on standard monomials, so it vanishes for elements of the extended
ideal.

So the ideal of leading terms of the extended ideal is the extension of the ideal of leading
terms of `I`, and, when `S` is nontrivial, the standard monomials of `I` and of its extension
agree, the normal form of the image of `f` modulo the extended ideal is the image of the normal
form of `f` modulo `I`, the quotient map `R[σ] ⧸ I → S[σ] ⧸ I.map (map φ)` sends the
standard-monomial basis to the standard-monomial basis, and the image of a reduced monic Gröbner
basis is a reduced monic Gröbner basis. Over a field every ideal is a Gröbner basis of itself
with unit leading coefficients, so these statements apply to every ideal. For weight-initial
ideals, see `MonomialOrder.IsGroebnerBasis.weightInitialIdeal_map` and
`Ideal.weightInitialIdeal_map`.

Without the hypothesis on the leading coefficients, the coefficient map need not preserve leading
monomials: over `ℤ`, the leading term of `2 X 0 + X 1` for the lexicographic order is `2 X 0`,
while its image over `ZMod 2` is `X 1`.

When `φ` is injective, the coefficient map preserves all supports, and more holds: remainders map
to remainders, the extended ideal contracts back to `I` when `I` has a Gröbner basis whose
nonzero members have unit leading coefficients, and conversely a subset `G ⊆ I` whose nonzero
members have unit leading coefficients (for instance a set of monic polynomials) is a (reduced
monic) Gröbner basis of `I` as soon as its image is one of the extended ideal.

## Main results

* `MonomialOrder.IsGroebnerBasis.map`: the image of a Gröbner basis of `I` whose nonzero members
  have unit leading coefficients is a Gröbner basis of `I.map (map φ)`.
* `MonomialOrder.IsGroebnerBasis.span_leadingTerm_map` and, over a field,
  `MonomialOrder.span_leadingTerm_map`: the ideal of leading terms of the extension of `I` is the
  extension of the ideal of leading terms of `I`.
* `MonomialOrder.IsGroebnerBasis.standardMonomials_map` and, over a field,
  `MonomialOrder.standardMonomials_map`: the extended ideal has the same standard monomials as
  `I`.
* `MonomialOrder.IsGroebnerBasis.normalForm_map`: normal forms commute with the coefficient map.
* `MonomialOrder.IsGroebnerBasis.quotientMap_basisQuotient`: the induced map of quotients sends
  the standard-monomial basis to the standard-monomial basis.
* `MonomialOrder.IsReducedGroebnerBasis.map`: the image of a reduced monic Gröbner basis is a
  reduced monic Gröbner basis of the extended ideal. By uniqueness, if the ideals of two reduced
  bases have the same extension, their members with the same leading exponent have the same image
  (`MonomialOrder.IsReducedGroebnerBasis.map_eq_map_of_degree_eq`).
* `MonomialOrder.IsRemainder.map`: for injective `φ`, if `r` is a remainder of `f` on division by
  `B`, then `map φ r` is a remainder of `map φ f` on division by `map φ '' B`.
* `MonomialOrder.isGroebnerBasis_map_iff` and `MonomialOrder.isReducedGroebnerBasis_map_iff`: for
  injective `φ`, a subset `G ⊆ I` whose nonzero members have unit leading coefficients is a
  Gröbner basis of `I` if and only if its image is one of the extended ideal, and a subset
  `G ⊆ I` is a reduced monic Gröbner basis of `I` if and only if its image is one of the extended
  ideal.
* `MonomialOrder.IsGroebnerBasis.comap_map_eq`: for injective `φ`, an ideal with a Gröbner basis
  whose nonzero members have unit leading coefficients is the contraction of its extension.
* `MonomialOrder.isGroebnerBasis_map_iff_of_field` and
  `MonomialOrder.isReducedGroebnerBasis_map_iff_of_field`: over a field, a set of polynomials is a
  (reduced monic) Gröbner basis of `I` if and only if its image is one of the extended ideal.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 2, §6, Theorem 6
  (Buchberger's criterion), which shows that over a field a Gröbner basis computation only
  involves the field of definition of the generators.
-/

public section

namespace MonomialOrder

open MvPolynomial

variable {σ R S : Type*} {m : MonomialOrder σ}

section CommSemiring

variable [CommSemiring R] [CommSemiring S] {φ : R →+* S} {f r : MvPolynomial σ R}
  {B : Set (MvPolynomial σ R)}

/-- An injective coefficient map carries a remainder of `f` on division by `B` to a remainder of
the image of `f` on division by the image of `B`. -/
theorem IsRemainder.map (hφ : Function.Injective φ) (h : m.IsRemainder f B r) :
    m.IsRemainder (MvPolynomial.map φ f) (MvPolynomial.map φ '' B) (MvPolynomial.map φ r) := by
  classical
  obtain ⟨g, hfg, hdeg⟩ := h.exists_linearCombination
  -- The quotient attached to `map φ b` is `map φ` of the quotient attached to `b`.
  let e : B → MvPolynomial.map φ '' B := fun b ↦ ⟨_, Set.mem_image_of_mem _ b.property⟩
  have he : Function.Injective e := fun b c hbc ↦
    Subtype.ext (map_injective φ hφ (congrArg Subtype.val hbc))
  let g' : B →₀ MvPolynomial σ S := g.mapRange (MvPolynomial.map φ) (map_zero _)
  refine isRemainder_iff.2 ⟨⟨g'.mapDomain e, ?_, ?_⟩, ?_⟩
  · rw [Finsupp.linearCombination_mapDomain, hfg, map_add, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
    simp [e]
  · rintro ⟨_, b, hb, rfl⟩
    have hgb : g'.mapDomain e ⟨_, Set.mem_image_of_mem _ hb⟩ = MvPolynomial.map φ (g ⟨b, hb⟩) :=
      Finsupp.mapDomain_apply_of_injective he g' ⟨b, hb⟩
    simpa only [hgb, m.withBotDegree_map_of_injective hφ] using hdeg ⟨b, hb⟩
  · rintro c hc _ ⟨b, hb, rfl⟩ hb0
    rw [support_map_of_injective _ hφ] at hc
    rw [m.degree_map_of_injective hφ]
    exact h.not_degree_le hc hb fun h ↦ hb0 (by rw [h, map_zero])

/-- A coefficient map carries a set of polynomials whose nonzero members have unit leading
coefficients to a set with the same property. -/
theorem isUnit_leadingCoeff_of_mem_image_map {G : Set (MvPolynomial σ R)} (φ : R →+* S)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    ∀ g ∈ map φ '' G, g ≠ 0 → IsUnit (m.leadingCoeff g) := by
  rintro _ ⟨g, hg, rfl⟩ hg0
  exact m.isUnit_leadingCoeff_map φ (hG g hg fun h ↦ hg0 (by rw [h, map_zero]))

end CommSemiring

section CommRing

variable [CommRing R] [CommRing S] {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}

section BaseChange

section NormalFormMap

variable (φ : R →+* S) (h : m.IsGroebnerBasis G I)
  (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))

/-- The `S`-linear map on `S[σ]` sending `X^a` to the image of the normal form of `X^a` modulo
`I`: the extension along `φ` of the normal form modulo `I`. -/
private noncomputable def normalFormMap : MvPolynomial σ S →ₗ[S] MvPolynomial σ S :=
  (basisMonomials σ S).constr S fun a ↦ map φ (h.normalForm hG (monomial a 1))

private theorem normalFormMap_monomial (a : σ →₀ ℕ) (s : S) :
    normalFormMap φ h hG (monomial a s) = s • map φ (h.normalForm hG (monomial a 1)) := by
  have : monomial a s = s • basisMonomials σ S a := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, LinearMap.map_smul, normalFormMap, Module.Basis.constr_basis]

private theorem normalFormMap_map (q : MvPolynomial σ R) :
    normalFormMap φ h hG (map φ q) = map φ (h.normalForm hG q) := by
  induction q using MvPolynomial.induction_on' with
  | monomial a r =>
    have : monomial a r = r • monomial a (1 : R) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [map_monomial, normalFormMap_monomial, this, LinearMap.map_smul]
    simp [smul_eq_C_mul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

/-- The extended normal form kills the extended ideal. -/
private theorem normalFormMap_eq_zero_of_mem {p : MvPolynomial σ S}
    (hp : p ∈ I.map (map φ)) : normalFormMap φ h hG p = 0 := by
  -- The extended ideal is spanned by `map φ '' I`, and each `a * map φ q` with `q ∈ I` is a
  -- combination of images of elements of `I` with coefficients in `S`.
  suffices ∀ a, normalFormMap φ h hG (a * p) = 0 by simpa using this 1
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    intro a
    induction a using MvPolynomial.induction_on' with
    | monomial u s =>
      have hmul : monomial u s * map φ q = s • map φ (monomial u 1 * q) := by
        simp [smul_eq_C_mul, ← mul_assoc, C_mul_monomial]
      rw [hmul, LinearMap.map_smul, normalFormMap_map,
        (h.normalForm_eq_zero_iff hG).2 (I.mul_mem_left _ hq), map_zero, smul_zero]
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  | zero => simp
  | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
  | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _

/-- The extended normal form fixes the polynomials supported on the standard monomials of `I`. -/
private theorem normalFormMap_eq_self {p : MvPolynomial σ S}
    (hp : p ∈ restrictSupport S (m.standardMonomials I)) : normalFormMap φ h hG p = p := by
  rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hstd : monomial a (1 : R) ∈ restrictSupport R (m.standardMonomials I) :=
    (monomial_mem_restrictSupport R).2 (.inl ((mem_restrictSupport_iff S).1 hp ha))
  simp [normalFormMap_monomial, h.normalForm_of_mem_restrictSupport hG hstd, smul_monomial]

include h hG in
/-- No nonzero element of the extended ideal is supported on the standard monomials of `I`. -/
private theorem eq_zero_of_mem_map_of_mem_restrictSupport {p : MvPolynomial σ S}
    (hpI : p ∈ I.map (map φ)) (hp : p ∈ restrictSupport S (m.standardMonomials I)) : p = 0 := by
  rw [← normalFormMap_eq_self φ h hG hp, normalFormMap_eq_zero_of_mem φ h hG hpI]

end NormalFormMap

/-- **Base change of Gröbner bases.** A coefficient map `φ : R →+* S` carries a Gröbner basis of
`I` whose nonzero members have unit leading coefficients, for instance a monic Gröbner basis, to a
Gröbner basis of the extended ideal `I.map (map φ)`. The map `φ` need not be injective. -/
theorem IsGroebnerBasis.map (φ : R →+* S) (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    m.IsGroebnerBasis (map φ '' G) (I.map (map φ)) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · refine .mk (fun g _ ↦ ?_) (Subsingleton.elim _ _)
    rw [Subsingleton.elim g 0]
    exact zero_mem _
  have hGI : MvPolynomial.map φ '' G ⊆ I.map (MvPolynomial.map φ) :=
    Set.image_subset_iff.2 fun g hg ↦ Ideal.mem_map_of_mem _ (h.subset hg)
  refine isGroebnerBasis_iff_isRemainder_zero.2 ⟨hGI, fun f hf ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_isRemainder (isUnit_leadingCoeff_of_mem_image_map φ hG) f
  -- The remainder lies in the extended ideal and is supported on the standard monomials of `I`.
  have hrI : r ∈ I.map (MvPolynomial.map φ) := by
    simpa using Ideal.sub_mem _ hf (Ideal.span_le.2 hGI hr.sub_mem_span)
  have hrs : r ∈ restrictSupport S (m.standardMonomials I) := by
    refine (mem_restrictSupport_iff S).2 fun c hc ↦ h.mem_standardMonomials_iff.2 fun g hg hg0 ↦ ?_
    have hu := hG g hg hg0
    rw [← m.degree_map_of_isUnit_leadingCoeff φ hu]
    exact hr.not_degree_le hc (Set.mem_image_of_mem _ hg)
      (m.map_ne_zero_of_leadingCoeff_ne_zero φ (hu.map φ).ne_zero)
  rwa [← eq_zero_of_mem_map_of_mem_restrictSupport φ h hG hrI hrs]

/-- **Leading terms of an extended ideal.** If `I` has a Gröbner basis whose nonzero members have
unit leading coefficients, then the ideal of leading terms of the extension of `I` along a
coefficient map `φ` is the extension of the ideal of leading terms of `I`. -/
theorem IsGroebnerBasis.span_leadingTerm_map (φ : R →+* S) (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    Ideal.span (m.leadingTerm '' (I.map (MvPolynomial.map φ) : Set (MvPolynomial σ S))) =
      (Ideal.span (m.leadingTerm '' I)).map (MvPolynomial.map φ) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  rw [(h.map φ hG).span_leadingTerm_image, h.span_leadingTerm_image, Ideal.map_span,
    Set.image_image, Set.image_image]
  refine congrArg _ (Set.image_congr fun g hg ↦ ?_)
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  exact m.leadingTerm_map_of_leadingCoeff_ne_zero φ (hG g hg hg0 |>.map φ).ne_zero

/-- **Standard monomials of an extended ideal.** If `I` has a Gröbner basis whose nonzero members
have unit leading coefficients, then the extension of `I` along a coefficient map `φ` to a
nontrivial ring has the same standard monomials as `I`. -/
theorem IsGroebnerBasis.standardMonomials_map [Nontrivial S] (φ : R →+* S)
    (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    m.standardMonomials (I.map (MvPolynomial.map φ)) = m.standardMonomials I := by
  ext c
  rw [(h.map φ hG).mem_standardMonomials_iff, h.mem_standardMonomials_iff]
  refine ⟨fun hc g hg hg0 ↦ ?_, ?_⟩
  · have hu := hG g hg hg0
    have := hc _ (Set.mem_image_of_mem _ hg)
      (m.map_ne_zero_of_leadingCoeff_ne_zero φ (hu.map φ).ne_zero)
    rwa [m.degree_map_of_isUnit_leadingCoeff φ hu] at this
  · rintro hc _ ⟨g, hg, rfl⟩ hg0
    have hg0' : g ≠ 0 := fun h ↦ hg0 (by rw [h, map_zero])
    rw [m.degree_map_of_isUnit_leadingCoeff φ (hG g hg hg0')]
    exact hc g hg hg0'

section NormalForm

variable {φ : R →+* S} {H : Set (MvPolynomial σ S)}

/-- **Normal forms commute with a change of coefficients.** Let `G` be a Gröbner basis of `I` and
`H` a Gröbner basis of the extended ideal `I.map (map φ)`, both with nonzero members having unit
leading coefficients. Then the normal form modulo the extended ideal of the image of `f` is the
image of the normal form of `f` modulo `I`.

For instance `H` may be `map φ '' G` (`MonomialOrder.IsGroebnerBasis.map`). Over a field `k`, this
applies to every ideal, with `G = I` (`MonomialOrder.isGroebnerBasis_self`). -/
theorem IsGroebnerBasis.normalForm_map (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (h' : m.IsGroebnerBasis H (I.map (MvPolynomial.map φ)))
    (hH : ∀ g ∈ H, g ≠ 0 → IsUnit (m.leadingCoeff g)) (f : MvPolynomial σ R) :
    h'.normalForm hH (MvPolynomial.map φ f) = MvPolynomial.map φ (h.normalForm hG f) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  refine (h'.normalForm_eq_iff hH).2 ⟨?_, ?_⟩
  · rw [h.standardMonomials_map φ hG]
    exact map_mem_restrictSupport φ (h.normalForm_mem_restrictSupport hG f)
  · rw [← map_sub]
    exact Ideal.mem_map_of_mem _ (h.sub_normalForm_mem hG f)

/-- **The standard-monomial basis under a change of coefficients.** In the setting of
`MonomialOrder.IsGroebnerBasis.normalForm_map`, if `S` is nontrivial, the map
`R[σ] ⧸ I → S[σ] ⧸ I.map (map φ)` induced by `φ` sends the basis vector of a standard monomial `c`
of `I` to the basis vector of `c`, which is a standard monomial of the extended ideal
(`MonomialOrder.IsGroebnerBasis.standardMonomials_map`). -/
theorem IsGroebnerBasis.quotientMap_basisQuotient [Nontrivial S] (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (h' : m.IsGroebnerBasis H (I.map (MvPolynomial.map φ)))
    (hH : ∀ g ∈ H, g ≠ 0 → IsUnit (m.leadingCoeff g)) (c : m.standardMonomials I) :
    Ideal.quotientMap _ (MvPolynomial.map φ) Ideal.le_comap_map (h.basisQuotient hG c) =
      h'.basisQuotient hH ⟨c, by rw [h.standardMonomials_map φ hG]; exact c.property⟩ := by
  simp

end NormalForm

/-- **Reduced Gröbner bases under a change of coefficients.** A coefficient map `φ` to a
nontrivial ring carries a reduced monic Gröbner basis of `I` to a reduced monic Gröbner basis of
the extended ideal `I.map (map φ)`. By uniqueness (`MonomialOrder.IsReducedGroebnerBasis.eq`), if
`I.map (map φ)` has a reduced monic Gröbner basis, for instance over a field, it is the image of
that of `I`. -/
theorem IsReducedGroebnerBasis.map [Nontrivial S] (φ : R →+* S)
    (h : m.IsReducedGroebnerBasis G I) :
    m.IsReducedGroebnerBasis (MvPolynomial.map φ '' G) (I.map (MvPolynomial.map φ)) := by
  have hG (g : MvPolynomial σ R) (hg : g ∈ G) : IsUnit (m.leadingCoeff g) :=
    (h.monic g hg).isUnit_leadingCoeff
  refine ⟨h.isGroebnerBasis.map φ fun g hg _ ↦ hG g hg, ?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact ((h.monic g hg).map φ).ne_zero
  · rintro _ ⟨g, hg, rfl⟩
    exact (h.monic g hg).map φ
  · rintro _ ⟨g, hg, rfl⟩ c hc _ ⟨g', hg', rfl⟩ hne
    rw [m.degree_map_of_isUnit_leadingCoeff φ (hG g' hg')]
    exact h.not_degree_le g hg c (support_map_subset φ g hc) g' hg' fun heq ↦ hne (by rw [heq])

/-- A change of coefficients to a nontrivial ring preserves the leading exponents of reduced
bases. -/
theorem IsReducedGroebnerBasis.image_degree_eq_of_map [Nontrivial S] (φ : R →+* S)
    {H : Set (MvPolynomial σ S)} (h : m.IsReducedGroebnerBasis G I)
    (h' : m.IsReducedGroebnerBasis H (I.map (MvPolynomial.map φ))) :
    m.degree '' H = m.degree '' G := by
  rw [h'.eq (h.map φ), Set.image_image]
  exact Set.image_congr fun g hg ↦
    m.degree_map_of_isUnit_leadingCoeff φ (h.monic g hg).isUnit_leadingCoeff

/-- Let `G` and `H` be reduced monic Gröbner bases of ideals `I` over `R` and `J` over `R'`, and
let coefficient maps `φ : R →+* T` and `ψ : R' →+* T` extend `I` and `J` to the same ideal. Then
members of `G` and `H` with the same leading exponent have the same image over `T`. This is how
reduced bases over two charts of a parameter space are compared on their overlap. -/
theorem IsReducedGroebnerBasis.map_eq_map_of_degree_eq {R' T : Type*} [CommRing R'] [CommRing T]
    {φ : R →+* T} {ψ : R' →+* T} {H : Set (MvPolynomial σ R')}
    {J : Ideal (MvPolynomial σ R')} (hG : m.IsReducedGroebnerBasis G I)
    (hH : m.IsReducedGroebnerBasis H J)
    (hIJ : I.map (MvPolynomial.map φ) = J.map (MvPolynomial.map ψ)) {g : MvPolynomial σ R}
    {h : MvPolynomial σ R'} (hg : g ∈ G) (hh : h ∈ H) (hdeg : m.degree g = m.degree h) :
    MvPolynomial.map φ g = MvPolynomial.map ψ h := by
  rcases subsingleton_or_nontrivial T with hT | hT
  · exact Subsingleton.elim _ _
  have hH' := hH.map ψ
  rw [← hIJ] at hH'
  refine (hG.map φ).eq_of_degree_eq hH' ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩ ?_
  rw [m.degree_map_of_isUnit_leadingCoeff φ (hG.monic g hg).isUnit_leadingCoeff,
    m.degree_map_of_isUnit_leadingCoeff ψ (hH.monic h hh).isUnit_leadingCoeff, hdeg]

end BaseChange

variable {φ : R →+* S}

/-- Let `φ` be an injective coefficient map and let `G ⊆ I` have nonzero members with unit leading
coefficients. Then `G` is a Gröbner basis of `I` if and only if `map φ '' G` is a Gröbner basis of
the extended ideal `I.map (map φ)`. -/
theorem isGroebnerBasis_map_iff (hφ : Function.Injective φ)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) (hGI : G ⊆ I) :
    m.IsGroebnerBasis (map φ '' G) (I.map (map φ)) ↔ m.IsGroebnerBasis G I := by
  refine ⟨fun h ↦ (isGroebnerBasis_iff_forall_exists_degree_le_degree hG).2
    ⟨hGI, fun p hp hp0 ↦ ?_⟩, fun h ↦ h.map φ hG⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, hg0, hle⟩ := h.exists_degree_le_degree (Ideal.mem_map_of_mem _ hp)
    ((map_ne_zero_iff _ (map_injective φ hφ)).2 hp0)
  rw [m.degree_map_of_injective hφ, m.degree_map_of_injective hφ] at hle
  exact ⟨g, hg, fun h ↦ hg0 (by rw [h, map_zero]), hle⟩

/-- **Contraction of an extended ideal.** If `I` has a Gröbner basis whose nonzero members have
unit leading coefficients, then the extension of `I` along an injective coefficient map `φ`
contracts back to `I`: a polynomial over `R` lying in the ideal generated by `I` over `S` already
lies in `I`. -/
theorem IsGroebnerBasis.comap_map_eq (hφ : Function.Injective φ) (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    (I.map (MvPolynomial.map φ)).comap (MvPolynomial.map φ) = I := by
  refine le_antisymm (fun f hf ↦ ?_) Ideal.le_comap_map
  -- The image of a remainder of `f` is a remainder of `map φ f ∈ I.map (map φ)`, hence zero.
  obtain ⟨r, hr⟩ := exists_isRemainder hG f
  have hr0 := ((h.map φ hG).remainder_eq_zero_iff_mem (hr.map hφ)).2 hf
  rw [map_eq_zero_iff _ (map_injective φ hφ)] at hr0
  exact (h.remainder_eq_zero_iff_mem hr).1 hr0

/-- **Leading terms under extension of a field of coefficients.** For a field `k` and a ring
homomorphism `φ : k →+* S`, for instance a field extension, the ideal of
leading terms of the extension of an ideal `I` of `k[σ]` is the extension of the ideal of leading
terms of `I`. -/
theorem span_leadingTerm_map {k : Type*} [Field k] (φ : k →+* S)
    (I : Ideal (MvPolynomial σ k)) :
    Ideal.span (m.leadingTerm '' (I.map (map φ) : Set (MvPolynomial σ S))) =
      (Ideal.span (m.leadingTerm '' I)).map (map φ) :=
  (isGroebnerBasis_self I).span_leadingTerm_map φ fun _ _ ↦ m.isUnit_leadingCoeff.2

/-- **Standard monomials under extension of a field of coefficients.** For a field `k` and a ring
homomorphism `φ : k →+* S` to a nontrivial ring, for instance a field extension, the extension of
an ideal `I` of `k[σ]` has the same standard monomials as `I`. -/
@[simp]
theorem standardMonomials_map {k : Type*} [Field k] [Nontrivial S] (φ : k →+* S)
    (I : Ideal (MvPolynomial σ k)) :
    m.standardMonomials (I.map (map φ)) = m.standardMonomials I :=
  (isGroebnerBasis_self I).standardMonomials_map φ fun _ _ ↦ m.isUnit_leadingCoeff.2

/-- Let `φ` be an injective coefficient map. A subset `G ⊆ I` is a reduced monic Gröbner basis of
`I` if and only if its image is a reduced monic Gröbner basis of the extended ideal
`I.map (map φ)`. -/
theorem isReducedGroebnerBasis_map_iff (hφ : Function.Injective φ) (hGI : G ⊆ I) :
    m.IsReducedGroebnerBasis (MvPolynomial.map φ '' G) (I.map (MvPolynomial.map φ)) ↔
      m.IsReducedGroebnerBasis G I := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmonic (g) (hg : g ∈ G) : m.Monic g := by
      apply hφ
      rw [map_one, ← m.leadingCoeff_map_of_injective hφ]
      exact h.monic _ (Set.mem_image_of_mem _ hg)
    refine ⟨(isGroebnerBasis_map_iff hφ (fun g hg _ ↦ ?_) hGI).1 h.isGroebnerBasis,
      fun g hg hg0 ↦ ?_, hmonic, fun g hg c hc g' hg' hne ↦ ?_⟩
    · exact (hmonic g hg).isUnit_leadingCoeff
    · exact h.ne_zero _ (Set.mem_image_of_mem _ hg) (by rw [hg0, map_zero])
    · have := h.not_degree_le _ (Set.mem_image_of_mem _ hg) c
        (by rwa [support_map_of_injective _ hφ]) _ (Set.mem_image_of_mem _ hg')
        ((map_injective φ hφ).ne hne)
      rwa [m.degree_map_of_injective hφ] at this
  · rcases subsingleton_or_nontrivial S with _ | _
    · -- Then `R` is the zero ring, over which a reduced basis is empty and the ideal is zero.
      have := hφ.subsingleton
      have hG : G = ∅ := Set.eq_empty_of_forall_notMem fun g hg ↦
        h.ne_zero g hg (Subsingleton.elim _ _)
      have hI : I = ⊥ := Subsingleton.elim _ _
      subst hG hI
      simp
    · exact h.map φ

/-- **Gröbner bases under extension of a field of coefficients.** For a field `k` and a ring
homomorphism `φ : k →+* S` to a nontrivial ring, for instance a field extension, a set `G` of
polynomials over `k` is a Gröbner basis of an ideal `I` if and only if its image is a Gröbner basis
of the extended ideal `I.map (map φ)`. Unlike `MonomialOrder.isGroebnerBasis_map_iff`, this does
not assume `G ⊆ I`, since the extended ideal contracts back to `I`. -/
theorem isGroebnerBasis_map_iff_of_field {k : Type*} [Field k] [Nontrivial S] (φ : k →+* S)
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)} :
    m.IsGroebnerBasis (map φ '' G) (I.map (map φ)) ↔ m.IsGroebnerBasis G I := by
  have hG (g : MvPolynomial σ k) (_ : g ∈ G) (hg : g ≠ 0) : IsUnit (m.leadingCoeff g) :=
    m.isUnit_leadingCoeff.2 hg
  refine ⟨fun h ↦ (isGroebnerBasis_map_iff φ.injective hG ?_).1 h, fun h ↦ h.map φ hG⟩
  rw [← (isGroebnerBasis_self (m := m) I).comap_map_eq φ.injective
    fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg]
  exact Set.image_subset_iff.1 h.subset

/-- **Reduced Gröbner bases under extension of a field of coefficients.** For a field `k` and a
ring homomorphism `φ : k →+* S` to a nontrivial ring, a set `G` of polynomials over `k` is a
reduced monic Gröbner basis of `I` if and only if its image is a reduced monic Gröbner basis of the
extended ideal `I.map (map φ)`. -/
theorem isReducedGroebnerBasis_map_iff_of_field {k : Type*} [Field k] [Nontrivial S]
    (φ : k →+* S) {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)} :
    m.IsReducedGroebnerBasis (map φ '' G) (I.map (map φ)) ↔ m.IsReducedGroebnerBasis G I :=
  ⟨fun h ↦ (isReducedGroebnerBasis_map_iff φ.injective
    ((isGroebnerBasis_map_iff_of_field φ).1 h.isGroebnerBasis).subset).1 h,
    fun h ↦ h.map φ⟩

end CommRing

end MonomialOrder
