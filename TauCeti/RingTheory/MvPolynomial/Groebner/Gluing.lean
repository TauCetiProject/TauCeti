/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Map
public import TauCeti.RingTheory.MvPolynomial.Localization.Gluing

/-!
# Gröbner bases on a cover of the coefficient ring by basic opens

Let `(fᵢ)` be a family generating the unit ideal of a commutative ring `R`, so that the basic
open subsets `D(fᵢ)` cover `Spec R`, let `Sᵢ` be the localization `R[1/fᵢ]` and let `I` be an
ideal of `R[σ]`. Being a Gröbner basis can be tested on this cover, and reduced monic Gröbner
bases given on the members of the cover glue as long as their leading exponents agree.

* `MonomialOrder.isGroebnerBasis_of_span_eq_top`: a set of polynomials over `R` whose nonzero
  members have unit leading coefficients is a Gröbner basis of `I` as soon as its image over
  each `Sᵢ` is a Gröbner basis of the extension of `I`.
* `MonomialOrder.isReducedGroebnerBasis_of_span_eq_top`: likewise for reduced monic Gröbner
  bases, testing only the nonzero `Sᵢ`.
* `MonomialOrder.exists_isReducedGroebnerBasis_of_span_eq_top`: if each extension of `I` to
  `Sᵢ[σ]` has a reduced monic Gröbner basis, with the same leading exponents over all nonzero
  `Sᵢ`, then `I` has a reduced monic Gröbner basis whose images are the given ones. By
  `MonomialOrder.IsReducedGroebnerBasis.eq` it is the only reduced monic Gröbner basis of `I`.

The tests use the localness of ideal membership and of equality in `R`
(`MvPolynomial.mem_of_forall_map_mem_map_away` and `IsLocalization.Away.eq_of_span_eq_top`): a
nonzero coefficient of a polynomial over `R` stays nonzero over some `Sᵢ`. For the gluing, the
members of the given bases with a prescribed leading exponent agree over the overlaps
`R[1/(fᵢfⱼ)]` by uniqueness of reduced bases, so they glue to a polynomial over `R`
(`MvPolynomial.existsUnique_map_eq_of_span_eq_top`).

The unit leading coefficients and the agreement of leading exponents cannot be dropped. Over
`R = k × k` with `f = (e₁, e₂)` the idempotents, so that `S₁ = S₂ = k`, the polynomial
`g = e₁ X₀ + e₂ X₁` maps to the reduced basis `{X₀}` of `(X₀)` over `S₁` and to the reduced basis
`{X₁}` of `(X₁)` over `S₂`, yet `{g}` is not a Gröbner basis of the ideal it generates, since that
ideal contains `e₂ g = e₂ X₁`, and no reduced monic Gröbner basis of this ideal exists.
Conversely, the images of a reduced monic Gröbner basis of `I` over the nonzero `Sᵢ` all have its
leading exponents (`MonomialOrder.IsReducedGroebnerBasis.image_degree_eq_of_map`). So reduced
bases given on the members of the cover come from a reduced basis over `R` exactly when their
leading exponents agree, as they do over a stratum of the parameter space on which the leading
exponents of the fibres are constant.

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
and let `Sᵢ = R[1/fᵢ]`. A set `G` of polynomials over `R` whose nonzero members have unit leading
coefficients is a Gröbner basis of an ideal `I` as soon as its image over each `Sᵢ` is a Gröbner
basis of the extension of `I` to `Sᵢ[σ]`. -/
theorem isGroebnerBasis_of_span_eq_top (hf : Ideal.span (Set.range f) = ⊤)
    {G : Set (MvPolynomial σ R)} (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (h : ∀ i, m.IsGroebnerBasis (map (algebraMap R (S i)) '' G)
      (I.map (map (algebraMap R (S i))))) :
    m.IsGroebnerBasis G I := by
  refine (isGroebnerBasis_iff_forall_exists_degree_le_degree hG).2
    ⟨fun g hg ↦ mem_of_forall_map_mem_map_away hf fun i ↦ (h i).subset ⟨g, hg, rfl⟩,
      fun p hp hp0 ↦ ?_⟩
  -- The leading coefficient of `p` survives over some `Sᵢ`, where `p` keeps its leading exponent.
  obtain ⟨i, hi⟩ : ∃ i, algebraMap R (S i) (m.leadingCoeff p) ≠ 0 := by
    by_contra! h'
    exact m.leadingCoeff_ne_zero_iff.2 hp0 (IsLocalization.Away.eq_zero_of_span_eq_top hf h')
  have : Nontrivial (S i) := nontrivial_of_ne _ _ hi
  obtain ⟨_, ⟨g, hg, rfl⟩, hg0, hle⟩ := (h i).exists_degree_le_degree
    (Ideal.mem_map_of_mem _ hp) (m.map_ne_zero_of_leadingCoeff_ne_zero _ hi)
  have hg0' : g ≠ 0 := by
    rintro rfl
    exact hg0 (map_zero _)
  rw [m.degree_map_of_isUnit_leadingCoeff _ (hG g hg hg0'),
    m.degree_map_of_leadingCoeff_ne_zero _ hi] at hle
  exact ⟨g, hg, hg0', hle⟩

/-- **Reduced Gröbner bases are local on the coefficients.** Let `(fᵢ)` generate the unit ideal
of a nontrivial ring `R` and let `Sᵢ = R[1/fᵢ]`. A set `G` of polynomials over `R` with unit
leading coefficients is a reduced monic Gröbner basis of an ideal `I` as soon as its image over
each nonzero `Sᵢ` is a reduced monic Gröbner basis of the extension of `I` to `Sᵢ[σ]`. -/
theorem isReducedGroebnerBasis_of_span_eq_top [Nontrivial R] (hf : Ideal.span (Set.range f) = ⊤)
    {G : Set (MvPolynomial σ R)} (hG : ∀ g ∈ G, IsUnit (m.leadingCoeff g))
    (h : ∀ i, Nontrivial (S i) → m.IsReducedGroebnerBasis (map (algebraMap R (S i)) '' G)
      (I.map (map (algebraMap R (S i))))) :
    m.IsReducedGroebnerBasis G I := by
  -- A nonzero element of `R` stays nonzero over some `Sᵢ`.
  have hne {a : R} (ha : a ≠ 0) : ∃ i, algebraMap R (S i) a ≠ 0 := by
    by_contra! h'
    exact ha (IsLocalization.Away.eq_zero_of_span_eq_top hf h')
  have hdeg {i : ι} (_ : Nontrivial (S i)) {g : MvPolynomial σ R} (hg : g ∈ G) :
      m.degree (map (algebraMap R (S i)) g) = m.degree g :=
    m.degree_map_of_isUnit_leadingCoeff _ (hG g hg)
  -- Distinct members of `G` have distinct leading exponents: they differ over some `Sᵢ`, where
  -- they are members of a reduced basis.
  have hinj {g g' : MvPolynomial σ R} (hg : g ∈ G) (hg' : g' ∈ G)
      (hgg' : m.degree g' = m.degree g) : g' = g := by
    by_contra hne'
    obtain ⟨i, hi⟩ := hne (m.leadingCoeff_ne_zero_iff.2 (sub_ne_zero.2 hne'))
    have hS : Nontrivial (S i) := nontrivial_of_ne _ _ hi
    have hmap : map (algebraMap R (S i)) g' ≠ map (algebraMap R (S i)) g := by
      rw [ne_eq, ← sub_eq_zero, ← map_sub]
      exact m.map_ne_zero_of_leadingCoeff_ne_zero _ hi
    exact (h i hS).not_degree_le _ ⟨g, hg, rfl⟩ _
      (m.degree_mem_support ((h i hS).ne_zero _ ⟨g, hg, rfl⟩)) _ ⟨g', hg', rfl⟩ hmap
      (by rw [hdeg hS hg, hdeg hS hg', hgg'])
  -- The leading coefficient of a member of `G` is `1` over each nonzero `Sᵢ`, hence over `R`.
  have hmonic {g : MvPolynomial σ R} (hg : g ∈ G) : m.Monic g := by
    refine IsLocalization.Away.eq_of_span_eq_top (S := S) hf fun i ↦ ?_
    rcases subsingleton_or_nontrivial (S i) with hS | hS
    · exact Subsingleton.elim _ _
    rw [map_one, ← m.leadingCoeff_map_of_leadingCoeff_ne_zero _ ((hG g hg).map _).ne_zero]
    exact (h i hS).monic _ ⟨g, hg, rfl⟩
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
extensions of `I` glue to a polynomial over `R`, provided `e` is a leading exponent of `Gᵢ` over
every nonzero `Sᵢ`. They agree over the overlaps `R[1/(fᵢfⱼ)]` by uniqueness of reduced bases. -/
private theorem exists_forall_map_mem_of_span_eq_top (hf : Ideal.span (Set.range f) = ⊤)
    {G : ∀ i, Set (MvPolynomial σ (S i))}
    (hG : ∀ i, m.IsReducedGroebnerBasis (G i) (I.map (map (algebraMap R (S i)))))
    {e : σ →₀ ℕ} (he : ∀ i, Nontrivial (S i) → e ∈ m.degree '' G i) :
    ∃ q : MvPolynomial σ R, ∀ i, Nontrivial (S i) →
      map (algebraMap R (S i)) q ∈ G i ∧ m.degree (map (algebraMap R (S i)) q) = e := by
  classical
  -- `sel i` is the member of `Gᵢ` with leading exponent `e`, or `0` if there is none.
  let sel (i : ι) : MvPolynomial σ (S i) :=
    if he : ∃ g ∈ G i, m.degree g = e then he.choose else 0
  have hsel {i : ι} (hS : Nontrivial (S i)) : sel i ∈ G i ∧ m.degree (sel i) = e := by
    have he' : ∃ g ∈ G i, m.degree g = e := he i hS
    simp only [sel, he', ↓reduceDIte]
    exact he'.choose_spec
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
    refine congrArg (I.map ·) (RingHom.ext fun q ↦ ?_)
    rw [RingHom.comp_apply, map_map]
    exact congrArg (map · q) (RingHom.ext hρ)
  have hcompat (i j : ι) : map (ρl i j) (sel i) = map (ρr i j) (sel j) := by
    rcases subsingleton_or_nontrivial (Localization.Away (f i * f j)) with hT | hT
    · exact Subsingleton.elim _ _
    have hi : Nontrivial (S i) := (ρl i j).domain_nontrivial
    have hj : Nontrivial (S j) := (ρr i j).domain_nontrivial
    exact (hG i).map_eq_map_of_degree_eq (hG j)
      ((hext i j i _ (hρl i j)).trans (hext i j j _ (hρr i j)).symm) (hsel hi).1 (hsel hj).1
      ((hsel hi).2.trans (hsel hj).2.symm)
  obtain ⟨q, hq, -⟩ := existsUnique_map_eq_of_span_eq_top hf hρl hρr sel hcompat
  exact ⟨q, fun i hS ↦ hq i ▸ hsel hS⟩

/-- A polynomial over a nontrivial ring `R` that is monic with leading exponent `e` over every
nonzero `Sᵢ` is monic with leading exponent `e`: its coefficients at `e` and above can be read off
over the `Sᵢ`. -/
private theorem monic_and_degree_eq_of_span_eq_top [Nontrivial R]
    (hf : Ideal.span (Set.range f) = ⊤) {p : MvPolynomial σ R} {e : σ →₀ ℕ}
    (h : ∀ i, Nontrivial (S i) →
      m.Monic (map (algebraMap R (S i)) p) ∧ m.degree (map (algebraMap R (S i)) p) = e) :
    m.Monic p ∧ m.degree p = e := by
  have hcoeff : p.coeff e = 1 := by
    refine IsLocalization.Away.eq_of_span_eq_top (S := S) hf fun i ↦ ?_
    rcases subsingleton_or_nontrivial (S i) with hS | hS
    · exact Subsingleton.elim _ _
    have h1 := (h i hS).1.coeff_degree
    rwa [(h i hS).2, coeff_map, ← map_one (algebraMap R (S i))] at h1
  have hdeg : m.degree p = e := by
    refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun d hd ↦ ?_)
      (m.le_degree (by simp [mem_support_iff, hcoeff])))
    obtain ⟨i, hi⟩ : ∃ i, algebraMap R (S i) (p.coeff d) ≠ 0 := by
      by_contra! h'
      exact mem_support_iff.1 hd (IsLocalization.Away.eq_zero_of_span_eq_top hf h')
    have hS : Nontrivial (S i) := nontrivial_of_ne _ _ hi
    rw [← (h i hS).2]
    exact m.le_degree (by rwa [mem_support_iff, coeff_map])
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hcoeff], hdeg⟩

/-- **Gluing reduced Gröbner bases.** Let `(fᵢ)` generate the unit ideal of `R` and let
`Sᵢ = R[1/fᵢ]`. Suppose that for each `i` the extension of an ideal `I` of `R[σ]` to `Sᵢ[σ]` has a
reduced monic Gröbner basis `Gᵢ`, and that all nonzero `Sᵢ` give the same set `E` of leading
exponents. Then `I` has a reduced monic Gröbner basis whose image over each nonzero `Sᵢ` is
`Gᵢ`. -/
theorem exists_isReducedGroebnerBasis_of_span_eq_top (hf : Ideal.span (Set.range f) = ⊤)
    {G : ∀ i, Set (MvPolynomial σ (S i))}
    (hG : ∀ i, m.IsReducedGroebnerBasis (G i) (I.map (map (algebraMap R (S i)))))
    {E : Set (σ →₀ ℕ)} (hE : ∀ i, Nontrivial (S i) → m.degree '' G i = E) :
    ∃ H : Set (MvPolynomial σ R), m.IsReducedGroebnerBasis H I ∧
      ∀ i, Nontrivial (S i) → map (algebraMap R (S i)) '' H = G i := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨∅, Subsingleton.elim ⊥ I ▸ isReducedGroebnerBasis_empty m,
      fun i _ ↦ absurd (algebraMap R (S i)).domain_nontrivial (not_nontrivial R)⟩
  -- For each `e ∈ E`, glue the members of the `Gᵢ` with leading exponent `e` to `q e`.
  have hex (e : σ →₀ ℕ) : ∃ q : MvPolynomial σ R, e ∈ E → ∀ i, Nontrivial (S i) →
      map (algebraMap R (S i)) q ∈ G i ∧ m.degree (map (algebraMap R (S i)) q) = e := by
    by_cases he : e ∈ E
    · obtain ⟨q, hq⟩ := exists_forall_map_mem_of_span_eq_top hf hG fun i hS ↦ hE i hS ▸ he
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨0, fun h ↦ absurd h he⟩
  choose q hq using hex
  -- Over a nonzero `Sᵢ` the image of `{q e | e ∈ E}` is `Gᵢ`.
  have himage (i : ι) (hS : Nontrivial (S i)) : map (algebraMap R (S i)) '' (q '' E) = G i := by
    rw [Set.image_image]
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun e he ↦ (hq e he i hS).1) fun g hg ↦ ?_
    have he : m.degree g ∈ E := hE i hS ▸ ⟨g, hg, rfl⟩
    exact ⟨m.degree g, he,
      (hG i).eq_of_degree_eq (hG i) (hq _ he i hS).1 hg (hq _ he i hS).2⟩
  refine ⟨q '' E, isReducedGroebnerBasis_of_span_eq_top hf ?_ fun i hS ↦ himage i hS ▸ hG i,
    himage⟩
  rintro _ ⟨e, he, rfl⟩
  exact (monic_and_degree_eq_of_span_eq_top hf fun i hS ↦
    ⟨(hG i).monic _ (hq e he i hS).1, (hq e he i hS).2⟩).1.isUnit_leadingCoeff

end MonomialOrder
