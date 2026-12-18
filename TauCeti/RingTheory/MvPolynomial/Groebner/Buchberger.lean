/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Representation
public import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Buchberger's criterion

Let `m` be a monomial order on `σ →₀ ℕ` and let `G` be a set of multivariate polynomials whose
nonzero members have unit leading coefficients, for instance any set of polynomials over a field.
Buchberger's criterion says that `G` is a Gröbner basis of the ideal it generates if and only if
`0` is a remainder of every S-polynomial `m.sPolynomial g₁ g₂` with `g₁, g₂ ∈ G` on division by `G`.
This turns the infinitely many conditions in the definition of a Gröbner basis into finitely many
checks when `G` is finite, and is the key step in the correctness of Buchberger's algorithm.

## Main results

* `MonomialOrder.IsGroebnerBasis.isRemainder_sPolynomial_zero`: the S-polynomials of a Gröbner
  basis have remainder `0`.
* `MonomialOrder.isGroebnerBasis_span_of_forall_hasRepresentationBelowLcm`: **Buchberger's
  criterion with `t`-representations**, if every S-polynomial `S(g₁, g₂)` of members of `G` is `0`
  or has a representation by `G` strictly below `lcm(lm g₁, lm g₂)`, then `G` is a Gröbner basis
  of `Ideal.span G`. The converse is `MonomialOrder.IsGroebnerBasis.hasRepresentationBelowLcm`.
* `MonomialOrder.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero`: **Buchberger's criterion**,
  if every S-polynomial of `G` has remainder `0` on division by `G`, then `G` is a Gröbner basis of
  `Ideal.span G`.
* `MonomialOrder.isGroebnerBasis_span_iff_forall_hasRepresentationBelowLcm`,
  `MonomialOrder.isGroebnerBasis_span_iff_isRemainder_sPolynomial_zero` and
  `MonomialOrder.isGroebnerBasis_iff_span_eq_and_isRemainder_sPolynomial_zero`: the resulting
  characterizations of Gröbner bases.

## Implementation notes

A remainder `0` of `f` on division by `G` is a *standard representation* `f = ∑ q_b * b` with
every `q_b * b` of degree at most that of `f`. The proof works with the `R`-span of the products
`X^a * b`, `b ∈ G`, whose degree `a + deg b` lies below a bound `d`. Products of degree exactly
`d` with `b ≠ 0` differ, after normalizing their leading coefficients, by monomial multiples of
S-polynomials `S(b, b')`. These have representations below `lcm(lm b, lm b')` by hypothesis
(`MonomialOrder.HasRepresentationBelowLcm`), hence their multiples have representations of degree
`< d`. A remainder `0` of `S(b, b')` gives such a representation, since a nonzero S-polynomial has
degree below the lcm. So a representation
of degree at most `d` of a polynomial whose coefficient at `d` vanishes can be replaced by one of
degree `< d`, and well-founded induction on `d` shows that every element of `Ideal.span G` has a
standard representation. Its leading monomial is then divisible by the leading monomial of an
element of `G`.

The theorems hold over any commutative ring, assuming only that the nonzero members of `G` have
unit leading coefficients; over a field this is `MonomialOrder.isUnit_leadingCoeff`.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 2, §6, Theorem 6
  (Buchberger's criterion) and Lemma 5 (cancellation of leading terms by S-polynomials); §9,
  Theorem 6 (the criterion with representations below the lcm).
* T. Becker, V. Weispfenning, *Gröbner Bases*, Graduate Texts in Mathematics 141, Springer,
  1993, Theorem 5.64 and its proof.
-/

public section

namespace MonomialOrder

open MvPolynomial

variable {σ R : Type*} {m : MonomialOrder σ} [CommRing R] {G : Set (MvPolynomial σ R)}
  {I : Ideal (MvPolynomial σ R)}

variable (m) in
/-- The `R`-span of the products `X^a * b` with `b ∈ G` whose degree `a + deg b`, read in `m.syn`,
lies in `s`. For `s = Set.Iic d` it consists of the polynomials having a representation
`∑ q_b * b` by `G` with `deg q_b + deg b ≤ d` for every `b`. -/
private noncomputable def degreeSpan (G : Set (MvPolynomial σ R)) (s : Set m.syn) :
    Submodule R (MvPolynomial σ R) :=
  Submodule.span R {p | ∃ b ∈ G, ∃ a, m.toSyn (a + m.degree b) ∈ s ∧ p = monomial a 1 * b}

private theorem monomial_one_mul_mem_degreeSpan {s : Set m.syn} {b : MvPolynomial σ R}
    (hb : b ∈ G) {a : σ →₀ ℕ} (has : m.toSyn (a + m.degree b) ∈ s) :
    monomial a 1 * b ∈ degreeSpan m G s :=
  Submodule.subset_span ⟨b, hb, a, has, rfl⟩

private theorem degreeSpan_mono {s t : Set m.syn} (hst : s ⊆ t) :
    degreeSpan m G s ≤ degreeSpan m G t :=
  Submodule.span_mono fun _ ⟨b, hb, a, has, hp⟩ ↦ ⟨b, hb, a, hst has, hp⟩

private theorem mem_degreeSpan_self {b : MvPolynomial σ R} (hb : b ∈ G) :
    b ∈ degreeSpan m G (Set.Iic (m.toSyn (m.degree b))) := by
  simpa using monomial_one_mul_mem_degreeSpan (s := Set.Iic _) hb (a := 0) (by simp)

private theorem monomial_mul_mem_degreeSpan {d : m.syn} {p : MvPolynomial σ R}
    (hp : p ∈ degreeSpan m G (Set.Iic d)) (c : σ →₀ ℕ) (r : R) :
    monomial c r * p ∈ degreeSpan m G (Set.Iic (m.toSyn c + d)) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨b, hb, a, had, rfl⟩ := hp
    have hcab : monomial c r * (monomial a 1 * b) = r • (monomial (c + a) 1 * b) := by
      simp only [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, monomial_mul_monomial, mul_one]
    rw [hcab]
    refine Submodule.smul_mem _ _ (monomial_one_mul_mem_degreeSpan hb ?_)
    rw [Set.mem_Iic, add_assoc, map_add]
    gcongr
    exact had
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r' x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

private theorem mul_mem_degreeSpan {d : m.syn} {p : MvPolynomial σ R}
    (hp : p ∈ degreeSpan m G (Set.Iic d)) (q : MvPolynomial σ R) :
    q * p ∈ degreeSpan m G (Set.Iic (m.toSyn (m.degree q) + d)) := by
  have hq : q * p = ∑ c ∈ q.support, monomial c (q.coeff c) * p := by
    rw [← Finset.sum_mul, ← q.as_sum]
  rw [hq]
  refine Submodule.sum_mem _ fun c hc ↦ degreeSpan_mono ?_ (monomial_mul_mem_degreeSpan hp c _)
  exact Set.Iic_subset_Iic.2 (by gcongr; exact m.le_degree hc)

/-- A polynomial with a `t`-representation by `G` lies in the span of the products of degree at
most `t`. -/
private theorem HasTRepresentation.mem_degreeSpan {t : σ →₀ ℕ} {f : MvPolynomial σ R}
    (h : HasTRepresentation m G t f) : f ∈ degreeSpan m G (Set.Iic (m.toSyn t)) := by
  obtain ⟨q, rfl, hq⟩ := hasTRepresentation_iff.1 h
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun b hb ↦ ?_
  rw [smul_eq_mul]
  refine degreeSpan_mono (Set.Iic_subset_Iic.2 ?_)
    (mul_mem_degreeSpan (mem_degreeSpan_self b.property) _)
  rw [add_comm, ← map_add]
  exact hq b (Finsupp.mem_support_iff.1 hb)

/-- Every element of `Ideal.span G` has a representation by `G` of some bounded degree. -/
private theorem exists_mem_degreeSpan_of_mem_span {f : MvPolynomial σ R}
    (hf : f ∈ Ideal.span G) : ∃ d, f ∈ degreeSpan m G (Set.Iic d) := by
  induction hf using Submodule.span_induction with
  | mem b hb => exact ⟨_, mem_degreeSpan_self hb⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hx⟩ := hx
    obtain ⟨d₂, hy⟩ := hy
    exact ⟨d₁ ⊔ d₂, add_mem (degreeSpan_mono (Set.Iic_subset_Iic.2 le_sup_left) hx)
      (degreeSpan_mono (Set.Iic_subset_Iic.2 le_sup_right) hy)⟩
  | smul q x _ hx =>
    obtain ⟨d, hx⟩ := hx
    exact ⟨_, mul_mem_degreeSpan hx q⟩

/-- An element of the span of the products of degree `< d` lies in the span of the products of
degree at most some `d' < d`. -/
private theorem eq_zero_or_exists_mem_degreeSpan_Iic {d : m.syn} {f : MvPolynomial σ R}
    (hf : f ∈ degreeSpan m G (Set.Iio d)) :
    f = 0 ∨ ∃ d' < d, f ∈ degreeSpan m G (Set.Iic d') := by
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨b, hb, a, had, rfl⟩ := hp
    exact .inr ⟨_, had, monomial_one_mul_mem_degreeSpan hb le_rfl⟩
  | zero => exact .inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | ⟨d₁, hd₁, hx⟩
    · rwa [zero_add]
    rcases hy with rfl | ⟨d₂, hd₂, hy⟩
    · rw [add_zero]
      exact .inr ⟨d₁, hd₁, hx⟩
    exact .inr ⟨d₁ ⊔ d₂, max_lt hd₁ hd₂, add_mem
      (degreeSpan_mono (Set.Iic_subset_Iic.2 le_sup_left) hx)
      (degreeSpan_mono (Set.Iic_subset_Iic.2 le_sup_right) hy)⟩
  | smul r x _ hx =>
    rcases hx with rfl | ⟨d', hd', hx⟩
    · exact .inl (smul_zero r)
    exact .inr ⟨d', hd', Submodule.smul_mem _ r hx⟩

/-- If an element of the span of the products whose degrees lie in `s` has a nonzero coefficient
at `e`, then one of these products, with `b ≠ 0`, has degree at least `e`. -/
private theorem exists_le_of_mem_degreeSpan {s : Set m.syn} {f : MvPolynomial σ R}
    (hf : f ∈ degreeSpan m G s) {e : σ →₀ ℕ} (he : f.coeff e ≠ 0) :
    ∃ b ∈ G, b ≠ 0 ∧ ∃ a, m.toSyn (a + m.degree b) ∈ s ∧ m.toSyn e ≤ m.toSyn (a + m.degree b) := by
  by_contra! H
  have hle : degreeSpan m G s ≤ LinearMap.ker (lcoeff R e) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, a, has, rfl⟩
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    simpa using m.coeff_eq_zero_of_lt
      ((m.toSyn_degree_monomial_mul_le a 1 b).trans_lt (H b hb hb0 a has))
  exact he (by simpa using hle hf)

/-- **The reduction step.** If every S-polynomial of `G` has a representation by `G` below the lcm
of the leading monomials, a representation of degree at most `D` of a polynomial whose coefficient
at `D` vanishes can be replaced by a representation of degree `< D`. -/
private theorem mem_degreeSpan_Iio_of_coeff_eq_zero
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hS : ∀ g₁ ∈ G, ∀ g₂ ∈ G, HasRepresentationBelowLcm m G g₁ g₂) {D : σ →₀ ℕ}
    {f : MvPolynomial σ R} (hf : f ∈ degreeSpan m G (Set.Iic (m.toSyn D))) (hfD : f.coeff D = 0) :
    f ∈ degreeSpan m G (Set.Iio (m.toSyn D)) := by
  by_cases htop : ∃ b₀ ∈ G, b₀ ≠ 0 ∧ m.degree b₀ ≤ D
  swap
  · -- No product of degree exactly `D` is nonzero, so every product has degree `< D`.
    simp only [not_exists, not_and] at htop
    refine Submodule.span_le.2 ?_ hf
    rintro _ ⟨b, hb, a, had, rfl⟩
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    refine monomial_one_mul_mem_degreeSpan hb (lt_of_le_of_ne had fun h ↦ ?_)
    exact htop b hb hb0 (m.toSyn.injective h ▸ le_add_self)
  -- Fix a normalized product `q₀` of degree `D`. Every product `p` of degree at most `D` satisfies
  -- `p - p.coeff D • q₀ ∈ degreeSpan m G (Set.Iio D)`, and this condition is linear in `p`.
  obtain ⟨b₀, hb₀, hb₀0, hb₀D⟩ := htop
  obtain ⟨u₀, hu₀⟩ := hG b₀ hb₀ hb₀0
  set q₀ := monomial (D - m.degree b₀) (↑u₀⁻¹ : R) * b₀
  have hle : degreeSpan m G (Set.Iic (m.toSyn D)) ≤ (degreeSpan m G (Set.Iio (m.toSyn D))).comap
      (LinearMap.id - (lcoeff R D).smulRight q₀) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, a, had, rfl⟩
    rcases eq_or_ne b 0 with rfl | _
    · simp
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, lcoeff_apply]
    rcases eq_or_ne (a + m.degree b) D with rfl | hne
    · -- The difference is a monomial multiple of `S(b, b₀)`, which has a representation of
      -- degree `t < deg b ⊔ deg b₀`.
      rw [coeff_monomial_mul, one_mul, ← leadingCoeff,
        m.monomial_one_mul_sub_smul_eq_monomial_mul_sPolynomial hb₀D u₀ hu₀]
      set L := m.degree b ⊔ m.degree b₀
      obtain hS0 | ⟨t, htL, ht⟩ := hasRepresentationBelowLcm_iff.1 (hS b hb b₀ hb₀)
      · simp [hS0]
      refine degreeSpan_mono (Set.Iic_subset_Iio.2 ?_)
        (monomial_mul_mem_degreeSpan ht.mem_degreeSpan _ _)
      calc m.toSyn (a + m.degree b - L) + m.toSyn t
          < m.toSyn (a + m.degree b - L) + m.toSyn L := by gcongr
        _ = m.toSyn (a + m.degree b) := by
            rw [← map_add, tsub_add_cancel_of_le (sup_le le_add_self hb₀D)]
    · -- The product has degree `< D`, so its coefficient at `D` vanishes.
      have hlt : m.toSyn (a + m.degree b) < m.toSyn D :=
        lt_of_le_of_ne had (m.toSyn.injective.ne hne)
      rw [m.coeff_eq_zero_of_lt ((m.toSyn_degree_monomial_mul_le a 1 b).trans_lt hlt), zero_smul,
        sub_zero]
      exact monomial_one_mul_mem_degreeSpan hb hlt
  simpa [hfD] using hle hf

/-- If every S-polynomial of `G` has a representation by `G` below the lcm of the leading
monomials, then every polynomial with a representation by `G` of degree at most `d` has a
representation of degree at most its own degree, so its leading monomial is divisible by the
leading monomial of a nonzero element of `G`. -/
private theorem exists_degree_le_degree_of_mem_degreeSpan
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hS : ∀ g₁ ∈ G, ∀ g₂ ∈ G, HasRepresentationBelowLcm m G g₁ g₂) (d : m.syn)
    {f : MvPolynomial σ R} (hf : f ∈ degreeSpan m G (Set.Iic d)) (hf0 : f ≠ 0) :
    ∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ m.degree f := by
  induction d using WellFoundedLT.induction generalizing f with
  | ind d ih =>
  obtain ⟨b, hb, hb0, a, had, hfa⟩ :=
    exists_le_of_mem_degreeSpan hf (m.coeff_degree_ne_zero_iff.2 hf0)
  rcases eq_or_ne (m.toSyn (m.degree f)) d with hfd | hfd
  · -- A product of degree exactly `deg f` occurs, so `deg b ≤ deg f`.
    have : a + m.degree b = m.degree f := m.toSyn.injective (le_antisymm (hfd ▸ had) hfa)
    exact ⟨b, hb, hb0, this ▸ le_add_self⟩
  · -- Otherwise `deg f < d`, and the representation can be improved.
    have hlt : m.toSyn (m.degree f) < d := lt_of_le_of_ne (hfa.trans had) hfd
    obtain ⟨D, rfl⟩ := m.toSyn.surjective d
    have hfD := mem_degreeSpan_Iio_of_coeff_eq_zero hG hS hf (m.coeff_eq_zero_of_lt hlt)
    obtain hf' | ⟨d', hd', hf'⟩ := eq_zero_or_exists_mem_degreeSpan_Iic hfD
    · exact absurd hf' hf0
    exact ih d' hd' hf' hf0

/-- The S-polynomials of two members of a Gröbner basis have remainder `0` on division by that
basis. -/
theorem IsGroebnerBasis.isRemainder_sPolynomial_zero (h : m.IsGroebnerBasis G I)
    {g₁ g₂ : MvPolynomial σ R} (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) :
    m.IsRemainder (m.sPolynomial g₁ g₂) G 0 :=
  h.isRemainder_zero_iff_mem.2 (sPolynomial_mem_ideal (h.subset hg₁) (h.subset hg₂))

/-- The S-polynomials of two members of a Gröbner basis have representations by that basis below
the lcm of their leading monomials. -/
theorem IsGroebnerBasis.hasRepresentationBelowLcm (h : m.IsGroebnerBasis G I)
    {g₁ g₂ : MvPolynomial σ R} (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) :
    HasRepresentationBelowLcm m G g₁ g₂ :=
  hasRepresentationBelowLcm_of_isRemainder_sPolynomial_zero
    (h.isRemainder_sPolynomial_zero hg₁ hg₂)

/-- **Buchberger's criterion with `t`-representations.** If the nonzero members of `G` have unit
leading coefficients and the S-polynomial of any two members `g₁, g₂` of `G` is `0` or has a
`t`-representation by `G` for some `t < lcm(lm g₁, lm g₂)`, then `G` is a Gröbner basis of the
ideal it generates. -/
theorem isGroebnerBasis_span_of_forall_hasRepresentationBelowLcm
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hS : ∀ g₁ ∈ G, ∀ g₂ ∈ G, HasRepresentationBelowLcm m G g₁ g₂) :
    m.IsGroebnerBasis G (Ideal.span G) := by
  refine (isGroebnerBasis_iff_forall_exists_degree_le_degree hG).2
    ⟨Ideal.subset_span, fun f hf hf0 ↦ ?_⟩
  obtain ⟨d, hfd⟩ := exists_mem_degreeSpan_of_mem_span (m := m) hf
  exact exists_degree_le_degree_of_mem_degreeSpan hG hS d hfd hf0

/-- **Buchberger's criterion with `t`-representations.** A set `G` whose nonzero members have unit
leading coefficients is a Gröbner basis of the ideal it generates if and only if the S-polynomial
of any two members of `G` is `0` or has a representation by `G` below the lcm of their leading
monomials. -/
theorem isGroebnerBasis_span_iff_forall_hasRepresentationBelowLcm
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    m.IsGroebnerBasis G (Ideal.span G) ↔
      ∀ g₁ ∈ G, ∀ g₂ ∈ G, HasRepresentationBelowLcm m G g₁ g₂ :=
  ⟨fun h _ hg₁ _ hg₂ ↦ h.hasRepresentationBelowLcm hg₁ hg₂,
    isGroebnerBasis_span_of_forall_hasRepresentationBelowLcm hG⟩

/-- **Buchberger's criterion.** If the nonzero members of `G` have unit leading coefficients and
the S-polynomial of any two members of `G` has remainder `0` on division by `G`, then `G` is a
Gröbner basis of the ideal it generates. -/
theorem isGroebnerBasis_span_of_isRemainder_sPolynomial_zero
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hS : ∀ g₁ ∈ G, ∀ g₂ ∈ G, m.IsRemainder (m.sPolynomial g₁ g₂) G 0) :
    m.IsGroebnerBasis G (Ideal.span G) :=
  isGroebnerBasis_span_of_forall_hasRepresentationBelowLcm hG fun _ hg₁ _ hg₂ ↦
    hasRepresentationBelowLcm_of_isRemainder_sPolynomial_zero (hS _ hg₁ _ hg₂)

/-- **Buchberger's criterion.** A set `G` whose nonzero members have unit leading coefficients is a
Gröbner basis of `I` if and only if it generates `I` and the S-polynomial of any two members of `G`
has remainder `0` on division by `G`. -/
theorem isGroebnerBasis_iff_span_eq_and_isRemainder_sPolynomial_zero
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    m.IsGroebnerBasis G I ↔
      Ideal.span G = I ∧ ∀ g₁ ∈ G, ∀ g₂ ∈ G, m.IsRemainder (m.sPolynomial g₁ g₂) G 0 := by
  refine ⟨fun h ↦ ⟨h.ideal_eq_span.symm, fun _ hg₁ _ hg₂ ↦
    h.isRemainder_sPolynomial_zero hg₁ hg₂⟩, ?_⟩
  rintro ⟨rfl, hS⟩
  exact isGroebnerBasis_span_of_isRemainder_sPolynomial_zero hG hS

/-- **Buchberger's criterion.** A set `G` whose nonzero members have unit leading coefficients is a
Gröbner basis of the ideal it generates if and only if the S-polynomial of any two members of `G`
has remainder `0` on division by `G`. -/
theorem isGroebnerBasis_span_iff_isRemainder_sPolynomial_zero
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    m.IsGroebnerBasis G (Ideal.span G) ↔
      ∀ g₁ ∈ G, ∀ g₂ ∈ G, m.IsRemainder (m.sPolynomial g₁ g₂) G 0 := by
  simpa using isGroebnerBasis_iff_span_eq_and_isRemainder_sPolynomial_zero (I := Ideal.span G) hG

end MonomialOrder
