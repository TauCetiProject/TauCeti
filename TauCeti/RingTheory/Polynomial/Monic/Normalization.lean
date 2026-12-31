/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import TauCeti.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.RingTheory.UniqueFactorizationDomain.MaxFactorMultiplicity
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Integral normalization in coefficient coordinates

The lower coefficients of the integral normalization of a nonzero degree `n` polynomial `f`
are `f.coeff i * f.leadingCoeff ^ (n - 1 - i)`. Expressing the normalization through
`monicOfCoeff` makes sense even when these coefficients specialize to a lower-degree polynomial:
the monic leading term is retained. This is the coefficient construction needed to normalize
analytic families across a vanishing leading coefficient.

`Polynomial.isRoot_integralNormalization_mul_iff` recovers the original root equation from
a normalized root scaled by the leading coefficient, including zero and constant polynomials.
The same scaling preserves root multiplicities
(`Polynomial.rootMultiplicity_integralNormalization_mul`); over a field the roots of the
normalization are exactly those of `f` multiplied by the leading coefficient
(`Polynomial.roots_integralNormalization`), so their number of distinct roots agrees
(`Polynomial.card_roots_toFinset_integralNormalization`), and in a commutative domain over the
field, multiplication by the leading coefficient is a bijection between the two root sets
(`Polynomial.rootSetIntegralNormalizationEquiv`). The normalization of a polynomial that splits
also splits (`Polynomial.Splits.integralNormalization`), and separability is inherited when the
leading coefficient is invertible (`Polynomial.Separable.integralNormalization`); for
`X * (X + 1) * (2 * X + 1)` over `ℤ` it is not. In particular, the normalization of
an irreducible polynomial of degree other than one has no root
(`Irreducible.eval_integralNormalization_ne_zero`).
`Polynomial.integralNormalization_eq_prod_X_sub_C` transports a complete linear
factorization, including repeated roots, to the normalized polynomial over any commutative ring.
`Polynomial.Monic.integralNormalization_C_mul` gives the underlying scalar-multiple identity
over a commutative semiring, even for a nonzero scalar that is a zero divisor.
Over a field, `Polynomial.normalizedFactors_integralNormalization` describes the change of
irreducible factors and `Polynomial.maxFactorMultiplicity_integralNormalization` shows that
their largest multiplicity is preserved.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable {R : Type*} [CommSemiring R] {f : R[X]} {n : ℕ}

/-- Integral normalization is the monic polynomial with its explicitly scaled lower
coefficients. Keeping the degree parameter fixed in this expression permits specialization
through a degree drop. -/
theorem monicOfCoeff_mul_pow_eq_integralNormalization (hf : f ≠ 0)
    (hdeg : f.natDegree = n) :
    monicOfCoeff (fun i : Fin n ↦ f.coeff i * f.leadingCoeff ^ (n - 1 - i)) =
      f.integralNormalization := by
  have : Nontrivial R := nontrivial_iff.mp ⟨⟨f, 0, hf⟩⟩
  rw [← monicOfCoeff_coeff (monic_integralNormalization hf)
    (by simpa only [natDegree_integralNormalization] using hdeg)]
  congr 1
  funext i
  rw [integralNormalization_coeff_ne_natDegree (by omega), hdeg]

end TauCeti.Polynomial

namespace Polynomial

/-- Normalizing a nonzero scalar multiple of a monic polynomial scales its roots by that
scalar. This holds even when the scalar is a zero divisor. -/
theorem Monic.integralNormalization_C_mul {R : Type*} [CommSemiring R] {p : R[X]}
    (hp : p.Monic) {a : R} (ha : a ≠ 0) :
    (C a * p).integralNormalization = p.scaleRoots a := by
  have hdeg : (C a * p).natDegree = p.natDegree :=
    natDegree_C_mul_of_mul_ne_zero (by rwa [hp.leadingCoeff, mul_one])
  have hne : C a * p ≠ 0 := hp.mul_left_ne_zero (C_ne_zero.mpr ha)
  ext i
  by_cases hi : i = p.natDegree
  · rw [hi, coeff_scaleRoots, tsub_self, pow_zero, mul_one, hp.coeff_natDegree]
    simpa only [hdeg] using integralNormalization_coeff_natDegree hne
  · rw [integralNormalization_coeff_ne_natDegree (by rwa [hdeg]), hdeg,
      hp.leadingCoeff_C_mul, coeff_C_mul, coeff_scaleRoots]
    by_cases hil : i < p.natDegree
    · have hsub : p.natDegree - 1 - i + 1 = p.natDegree - i := by omega
      rw [mul_comm a, mul_assoc, ← pow_succ', hsub]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

variable {K : Type*} [CommSemiring K] [IsDomain K]

/-- Integral normalization preserves the root equation after scaling by the leading coefficient.
This includes the zero polynomial and nonzero constants. -/
theorem isRoot_integralNormalization_mul_iff (f : K[X]) (z : K) :
    f.integralNormalization.IsRoot (f.leadingCoeff * z) ↔ f.IsRoot z := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  rcases Nat.eq_zero_or_pos f.natDegree with hd | hd
  · rw [eq_C_of_natDegree_eq_zero hd] at hf ⊢
    simp [integralNormalization_C (C_ne_zero.1 hf), C_ne_zero.1 hf]
  · have heval := integralNormalization_eval₂_leadingCoeff_mul hd (RingHom.id K) z
    simp only [RingHom.id_apply, eval₂_id] at heval
    rw [IsRoot.def, IsRoot.def, heval,
      mul_eq_zero, or_iff_right (pow_ne_zero _ (leadingCoeff_ne_zero.2 hf))]

/-- Integral normalization preserves the multiplicity of a root scaled by the leading
coefficient. Zero polynomials and constants are included. -/
@[simp]
theorem rootMultiplicity_integralNormalization_mul {R : Type*} [CommRing R] [IsDomain R]
    (f : R[X]) (z : R) :
    f.integralNormalization.rootMultiplicity (f.leadingCoeff * z) = f.rootMultiplicity z := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  have hlc := leadingCoeff_ne_zero.2 hf
  have h := f.rootMultiplicity_scaleRoots (a := z) (IsRegular.of_ne_zero hlc).left
  rwa [← integralNormalization_mul_C_leadingCoeff,
    rootMultiplicity_mul (mul_ne_zero (monic_integralNormalization hf).ne_zero (C_ne_zero.2 hlc)),
    rootMultiplicity_C, add_zero] at h

/-- The integral normalization of a separable polynomial with invertible leading coefficient is
separable. -/
theorem Separable.integralNormalization {R : Type*} [CommSemiring R] {p : R[X]} (hp : p.Separable)
    (hlc : IsUnit p.leadingCoeff) : p.integralNormalization.Separable :=
  (hp.scaleRoots hlc).of_dvd (Dvd.intro _ (integralNormalization_mul_C_leadingCoeff p))

/-- The integral normalization of a polynomial that splits also splits. -/
theorem Splits.integralNormalization {R : Type*} [CommSemiring R] {p : R[X]} (hp : p.Splits) :
    p.integralNormalization.Splits := by
  obtain rfl | h0 := eq_or_ne p 0
  · simp
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset'.mp hp
  have hm' := monic_multiset_prod_of_monic m (X + C ·) fun a _ ↦ monic_X_add_C a
  rw [hm, hm'.integralNormalization_C_mul
    (leadingCoeff_ne_zero.mpr h0)]
  exact Splits.scaleRoots (.multisetProd <| by simp [Splits.X_add_C]) _

/-- In a commutative domain containing the coefficient ring, an element is a root of `p` exactly
when its multiple by the leading coefficient of `p` is a root of the integral normalization
of `p`. -/
@[simp]
theorem algebraMap_leadingCoeff_mul_mem_rootSet_integralNormalization_iff {R E : Type*}
    [CommRing R] [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E] {p : R[X]} {x : E} :
    algebraMap R E p.leadingCoeff * x ∈ p.integralNormalization.rootSet E ↔ x ∈ p.rootSet E := by
  obtain rfl | hp := eq_or_ne p 0
  · simp
  have hinj := FaithfulSMul.algebraMap_injective R E
  have : Nontrivial R := nontrivial_iff.mp ⟨⟨p, 0, hp⟩⟩
  have h := isRoot_integralNormalization_mul_iff (p.map (algebraMap R E)) x
  rw [integralNormalization_map _ p ((map_ne_zero_iff _ hinj).mpr (leadingCoeff_ne_zero.mpr hp)),
    leadingCoeff_map_of_injective hinj] at h
  simpa [mem_rootSet', Polynomial.map_ne_zero_iff hinj, hp,
    (monic_integralNormalization hp).ne_zero] using h

section Field

variable {F : Type*} [Field F]

/-- Over a field, the roots of `p.integralNormalization` are those of `p` multiplied by the
leading coefficient of `p`, with multiplicities. -/
theorem roots_integralNormalization (p : F[X]) :
    p.integralNormalization.roots = p.roots.map (p.leadingCoeff * ·) := by
  obtain rfl | hp := eq_or_ne p 0
  · simp
  have ha := leadingCoeff_ne_zero.2 hp
  rw [← roots_C_mul _ ha, mul_comm, integralNormalization_mul_C_leadingCoeff,
    roots_scaleRoots _ (isUnit_iff_ne_zero.mpr ha)]

/-- Over a field, integral normalization preserves the number of distinct roots. -/
@[simp]
theorem card_roots_toFinset_integralNormalization [DecidableEq F] (p : F[X]) :
    p.integralNormalization.roots.toFinset.card = p.roots.toFinset.card := by
  obtain rfl | hp := eq_or_ne p 0
  · simp
  rw [roots_integralNormalization, Multiset.toFinset_map,
    Finset.card_image_of_injective _ (mul_right_injective₀ (leadingCoeff_ne_zero.2 hp))]

/-- Over a field, the integral normalization of an irreducible polynomial of degree other than one
has no root. -/
theorem _root_.Irreducible.eval_integralNormalization_ne_zero {p : F[X]} (hirr : Irreducible p)
    (hdeg : p.natDegree ≠ 1) (z : F) : p.integralNormalization.eval z ≠ 0 := by
  have h := roots_integralNormalization p
  rw [roots_eq_zero_of_irreducible_of_natDegree_ne_one hirr hdeg, Multiset.map_zero,
    roots_eq_zero_iff_not_isRoot (monic_integralNormalization hirr.ne_zero).ne_zero] at h
  exact h z

variable {E : Type*} [CommRing E] [IsDomain E] [Algebra F E]

variable (E) in
/-- The bijection `x ↦ a * x` from the roots of `p` to those of its integral normalization, where
`a` is the leading coefficient of `p`. For `p = 0` both root sets are empty. -/
def rootSetIntegralNormalizationEquiv (p : F[X]) :
    p.rootSet E ≃ p.integralNormalization.rootSet E where
  toFun x := ⟨algebraMap F E p.leadingCoeff * x,
    algebraMap_leadingCoeff_mul_mem_rootSet_integralNormalization_iff.mpr x.property⟩
  invFun y := ⟨algebraMap F E p.leadingCoeff⁻¹ * y, by
    have hp : p ≠ 0 := by rintro rfl; simpa using y.property
    rw [← algebraMap_leadingCoeff_mul_mem_rootSet_integralNormalization_iff, ← mul_assoc,
      ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hp), map_one, one_mul]
    exact y.property⟩
  left_inv x := by
    have hp : p ≠ 0 := by rintro rfl; simpa using x.property
    ext
    simp [← mul_assoc, ← map_mul, hp]
  right_inv y := by
    have hp : p ≠ 0 := by rintro rfl; simpa using y.property
    ext
    simp [← mul_assoc, ← map_mul, hp]

/-- The bijection `Polynomial.rootSetIntegralNormalizationEquiv` multiplies by the leading
coefficient. -/
@[simp]
theorem coe_rootSetIntegralNormalizationEquiv_apply (p : F[X]) (x : p.rootSet E) :
    (rootSetIntegralNormalizationEquiv E p x : E) = algebraMap F E p.leadingCoeff * x :=
  (rfl)

/-- The inverse of `Polynomial.rootSetIntegralNormalizationEquiv` multiplies by the inverse of the
leading coefficient. -/
@[simp]
theorem coe_rootSetIntegralNormalizationEquiv_symm_apply (p : F[X])
    (y : p.integralNormalization.rootSet E) :
    ((rootSetIntegralNormalizationEquiv E p).symm y : E) =
      algebraMap F E p.leadingCoeff⁻¹ * y :=
  (rfl)

open UniqueFactorizationMonoid

/-- Integral normalization scales each irreducible factor by the same change of roots. -/
theorem normalizedFactors_integralNormalization [DecidableEq F]
    (g : F[X]) (hg : g.leadingCoeff ≠ 0) :
    normalizedFactors g.integralNormalization =
      (normalizedFactors g).map (scaleRootsMulEquiv (Units.mk0 _ hg)) := by
  -- Up to a constant, the normalization is the image of `g` under a multiplicative equivalence.
  have hassoc : Associated g.integralNormalization (scaleRootsMulEquiv (Units.mk0 _ hg) g) := by
    rw [scaleRootsMulEquiv_apply, Units.val_mk0, ← integralNormalization_mul_C_leadingCoeff]
    exact associated_mul_unit_right _ _ (isUnit_C.mpr hg.isUnit)
  rw [hassoc.normalizedFactors_eq, normalizedFactors_map_mulEquiv]
  intro q
  simp [normalize_apply, mul_scaleRoots_of_noZeroDivisors]

/-- Integral normalization preserves the largest multiplicity of an irreducible factor. -/
theorem maxFactorMultiplicity_integralNormalization [DecidableEq F] (g : F[X]) :
    maxFactorMultiplicity g.integralNormalization = maxFactorMultiplicity g := by
  classical
  by_cases hg : g = 0
  · simp [hg]
  have hc := leadingCoeff_ne_zero.mpr hg
  apply eq_of_forall_ge_iff
  intro m
  rw [maxFactorMultiplicity_le_iff, maxFactorMultiplicity_le_iff,
    normalizedFactors_integralNormalization g hc]
  simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Multiset.count_map_eq_count' _ _ (scaleRootsMulEquiv (Units.mk0 _ hc)).injective]

end Field

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- A complete linear factorization becomes a monic factorization under integral
normalization, with every root multiplied by the original leading coefficient.
Repeated roots and constant polynomials are included, and the coefficient ring may have
zero divisors. -/
theorem integralNormalization_eq_prod_X_sub_C (f : R[X]) (r : ι → R)
    (hf : f ≠ 0) (hfac : f = C f.leadingCoeff * ∏ i, (X - C (r i))) :
    f.integralNormalization = ∏ i, (X - C (r i * f.leadingCoeff)) := by
  classical
  have hmonic := monic_prod_X_sub_C r Finset.univ
  calc
    f.integralNormalization = (∏ i, (X - C (r i))).scaleRoots f.leadingCoeff := by
      conv_lhs => rw [hfac]
      exact hmonic.integralNormalization_C_mul (leadingCoeff_ne_zero.mpr hf)
    _ = ∏ i, (X - C (r i * f.leadingCoeff)) := by
      rw [prod_scaleRoots_of_monic _ _ _ (fun i _ ↦ monic_X_sub_C (r i))]
      simp

end Polynomial
