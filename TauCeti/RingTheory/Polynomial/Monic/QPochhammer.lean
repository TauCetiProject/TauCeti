/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
public import TauCeti.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.QCalculus.Series
import TauCeti.Analysis.SpecialFunctions.QPochhammer.PowerSeries
import TauCeti.Logic.Equiv.Basic
import TauCeti.RingTheory.Polynomial.Monic.EulerProduct
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.QCalculus.EulerProduct
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Products of q-Pochhammer series over the monic irreducible polynomials of a finite field

Let `F` be a finite field with `q` elements, and `U_u(X) = ∑ₖ Xᵏ / (u; u)ₖ` the reciprocal
`u`-Pochhammer series `TauCeti.qPochhammerInvSeries u`. The Euler product
`∏_f (1 - X ^ deg f) = 1 - q X` over the monic irreducible polynomials `f` over `F` gives
`∏_f U_{u ^ deg f}(u ^ deg f X ^ deg f) = U_u(q u X)` for every parameter `u` of a commutative ring
such that all `1 - uⁿ` with `n > 0` are units. At `u = q⁻¹`, leaving out the factor of `f = X`
leaves the geometric series:

`(1 - X)⁻¹ = ∏_{n ≥ 1} U_{q⁻ⁿ}(q⁻ⁿ Xⁿ) ^ β*(n)`,

with `β*(n)` the number of monic irreducible polynomials of degree `n` other than `X`. Formally
`U_u(u X) = ∏_{r ≥ 1} (1 - uʳ X)⁻¹`, so this is
`(1 - X)⁻¹ = ∏_{n ≥ 1} ∏_{r ≥ 1} (1 - q ^ (-r n) Xⁿ) ^ (-β*(n))`.

The products over `f` and over `n` in the results below converge coefficientwise, for every topology
on the coefficients. The products over `r` converge coefficientwise over a normed field of
characteristic zero in which `‖q⁻¹‖ < 1`, such as `ℝ`, by Euler's product; the double product is
derived from the formal statement.

## Main results

* `TauCeti.hasProd_expand_rescale_qPochhammerInvSeries_monicIrreducible`: the product over all
  monic irreducible polynomials.
* `TauCeti.hasProd_expand_rescale_qPochhammerInvSeries_monicIrreducible_ne_X`: the product over
  those other than `X`.
* `TauCeti.Polynomial.MonicIrreducible.coeff_rescale_qPochhammerInvSeries`: the coefficients of
  `U_u(u a X)` at `u = q ^ (-deg f)`, the factors of the cycle index at size weights.
* `TauCeti.hasProd_inv_one_sub_X`: the product formula for `(1 - X)⁻¹`.
* `TauCeti.hasProd_tprod_inv_one_sub_X`: the same as a double product over a normed field.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Corollary 1.10.11(a). The printed exponent `q ^ (r n)` should be `q ^ (-r n)`.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, theorem `hasProd_one_sub_X_inv` of
  `EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean`: the corrected statement, as a
  double product over `ℝ`. The proof there specializes the cycle index of the matrix algebra; the
  proof here uses the Euler product instead.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TauCeti

open _root_.TauCeti.Polynomial (MonicIrreducible)

variable (F : Type*) [Field F] [Finite F]

section CommRing

variable {R : Type*} [CommRing R] [TopologicalSpace R] {u : R}

/-- **The product of the `U_{u ^ deg f}(u ^ deg f X ^ deg f)` over the monic irreducible
polynomials** `f` over a finite field with `q` elements is `U_u(q u X)`, where
`U_u(X) = ∑ₖ Xᵏ / (u; u)ₖ`, when every `1 - uⁿ` with `n > 0` is a unit. -/
theorem hasProd_expand_rescale_qPochhammerInvSeries_monicIrreducible
    (hu : ∀ n, IsUnit (1 - u ^ (n + 1))) :
    HasProd (fun f : MonicIrreducible F ↦ expand f.val.natDegree f.property.2.natDegree_pos.ne'
        (rescale (u ^ f.val.natDegree) (qPochhammerInvSeries (u ^ f.val.natDegree))))
      (rescale (Nat.card F * u) (qPochhammerInvSeries u)) := by
  refine WithPiTopology.hasProd_of_hasProd_bot ?_
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := discreteTopology_bot R
  refine hasProd_expand_rescale_qPochhammerInvSeries
    (m := fun f : MonicIrreducible F ↦ ⟨f.val.natDegree, f.property.2.natDegree_pos⟩)
    (finite_monicIrreducible_natDegree_le F) hu
    (hasProd_monicIrreducible_one_sub_X_pow R) (by simp) ?_
  -- The shift identity `(1 - X) U_u(X) = U_u(u X)`, rescaled by `q u`.
  have h := congrArg (rescale (Nat.card F * u)) (one_sub_X_mul_qPochhammerInvSeries hu)
  rw [rescale_rescale] at h
  rw [rescale_rescale, mul_comm (Nat.card F * u) u, ← h]
  simp [rescale_X, mul_assoc]

/-- **The product over the monic irreducible polynomials other than `X`.** Over a finite field with
`q` elements, the product of the `U_{u ^ deg f}(u ^ deg f X ^ deg f)` over the monic irreducible
polynomials `f ≠ X` is `U_u(q u X) / U_u(u X) = E_u(u X) U_u(q u X)`, where
`U_u(X) = ∑ₖ Xᵏ / (u; u)ₖ` and `E_u` is its inverse, when every `1 - uⁿ` with `n > 0` is a unit. -/
theorem hasProd_expand_rescale_qPochhammerInvSeries_monicIrreducible_ne_X
    (hu : ∀ n, IsUnit (1 - u ^ (n + 1))) :
    HasProd (fun f : {f : MonicIrreducible F // f.val ≠ Polynomial.X} ↦
        expand f.val.val.natDegree f.val.property.2.natDegree_pos.ne'
          (rescale (u ^ f.val.val.natDegree) (qPochhammerInvSeries (u ^ f.val.val.natDegree))))
      (rescale u (qPochhammerSeries u) * rescale (Nat.card F * u) (qPochhammerInvSeries u)) := by
  refine WithPiTopology.hasProd_of_hasProd_bot ?_
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := discreteTopology_bot R
  classical
  let x : MonicIrreducible F := ⟨Polynomial.X, Polynomial.monic_X, Polynomial.irreducible_X⟩
  let g (f : MonicIrreducible F) : R⟦X⟧ :=
    expand f.val.natDegree f.property.2.natDegree_pos.ne'
      (rescale (u ^ f.val.natDegree) (qPochhammerInvSeries (u ^ f.val.natDegree)))
  -- Multiply the factor of `X` in the full product by its inverse `E_u(u X)`.
  have hx : g x * rescale u (qPochhammerSeries u) = 1 := by
    have h := congrArg (rescale u) (qPochhammerSeries_mul_qPochhammerInvSeries hu)
    rw [map_mul, map_one, mul_comm] at h
    simpa [g, x] using h
  have h := (hasProd_expand_rescale_qPochhammerInvSeries_monicIrreducible F hu).mul
    (hasProd_ite_eq x (rescale u (qPochhammerSeries u)))
  rw [mul_comm] at h
  refine (hasProd_subtype_iff_mulIndicator (f := g) (s := {f | f.val ≠ Polynomial.X})).mpr
    (h.congr_fun fun f ↦ ?_)
  by_cases hf : f = x
  · rw [hf, Set.mulIndicator_of_notMem (by simp [x]), ite_eq_left rfl]
    exact hx.symm
  · rw [Set.mulIndicator_of_mem (fun h ↦ hf (Subtype.ext h)), ite_eq_right hf, mul_one]

end CommRing

section Algebra

variable {R A : Type*} [Semiring R] [CommRing A] [Algebra ℚ A]

/-- The coefficients of the factor at `f` of the cycle index at size weights: for a monic
irreducible polynomial `f` over a semiring with `q` elements, put `u = q ^ (-deg f)` and
`U_u(y) = ∑_k yᵏ / (u; u)_k`. Then the coefficient of `xᵏ` in `U_u(u a x)` is
`a ^ k * (uᵏ / (u; u)ₖ)`, for every weight `a`. This is
`TauCeti.coeff_rescale_map_mul_qPochhammerInvSeries` at `u = q ^ (-deg f)`. -/
theorem Polynomial.MonicIrreducible.coeff_rescale_qPochhammerInvSeries (f : MonicIrreducible R)
    (a : A) (k : ℕ) :
    coeff k (rescale (algebraMap ℚ A ((Nat.card R : ℚ)⁻¹ ^ f.val.natDegree) * a)
        (qPochhammerInvSeries (algebraMap ℚ A ((Nat.card R : ℚ)⁻¹ ^ f.val.natDegree)))) =
      a ^ k * algebraMap ℚ A (((Nat.card R : ℚ)⁻¹ ^ f.val.natDegree) ^ k /
        qPochhammer ((Nat.card R : ℚ)⁻¹ ^ f.val.natDegree) ((Nat.card R : ℚ)⁻¹ ^ f.val.natDegree)
          k) := by
  -- A monic irreducible polynomial is not `1`, so `R` is nontrivial and `f` has positive degree.
  have : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact f.property.2.not_isUnit (isUnit_of_subsingleton _)
  have hd : f.val.natDegree ≠ 0 :=
    fun h ↦ f.property.2.not_isUnit (f.property.1.natDegree_eq_zero.mp h ▸ isUnit_one)
  have hu (n : ℕ) : IsUnit (1 - ((Nat.card R : ℚ)⁻¹ ^ f.val.natDegree) ^ (n + 1)) := by
    simpa only [← pow_mul] using isUnit_one_sub_inv_natCard_pow R (mul_ne_zero hd n.succ_ne_zero)
  rw [coeff_rescale_map_mul_qPochhammerInvSeries _ hu, Ring.inverse_eq_inv', div_eq_mul_inv]

end Algebra

/-- **The product formula for `(1 - X)⁻¹`.** Over a finite field with `q` elements, let `β*(n)` be
the number of monic irreducible polynomials of degree `n` other than `X`. Over a field of
characteristic zero, `(1 - X)⁻¹ = ∏_{n ≥ 1} U_{q⁻ⁿ}(q⁻ⁿ Xⁿ) ^ β*(n)`, where
`U_u(X) = ∑ₖ Xᵏ / (u; u)ₖ`; the factors are indexed by `n - 1`. -/
theorem hasProd_inv_one_sub_X (K : Type*) [Field K] [CharZero K] [TopologicalSpace K] :
    HasProd (fun n : ℕ ↦ expand (n + 1) n.succ_ne_zero
        (rescale ((Nat.card F : K)⁻¹ ^ (n + 1))
          (qPochhammerInvSeries ((Nat.card F : K)⁻¹ ^ (n + 1)))) ^
        (Polynomial.monicIrreduciblesOfDegree F (n + 1) \ {Polynomial.X}).ncard)
      (1 - X : K⟦X⟧)⁻¹ := by
  have hq : (Nat.card F : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  set u : K := (Nat.card F : K)⁻¹
  have hu (n : ℕ) : IsUnit (1 - u ^ (n + 1)) := isUnit_one_sub_inv_natCard_pow F n.succ_ne_zero
  -- The product over the `f ≠ X` is `E_u(u X) U_u(X)`, the geometric series.
  have hval : rescale u (qPochhammerSeries u) * qPochhammerInvSeries u = (1 - X)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    calc rescale u (qPochhammerSeries u) * qPochhammerInvSeries u * (1 - X)
        = rescale u (qPochhammerSeries u) * ((1 - X) * qPochhammerInvSeries u) := by ring
      _ = rescale u (qPochhammerSeries u * qPochhammerInvSeries u) := by
        rw [one_sub_X_mul_qPochhammerInvSeries hu, map_mul]
      _ = 1 := by rw [qPochhammerSeries_mul_qPochhammerInvSeries hu, map_one]
  have hprod := hasProd_expand_rescale_qPochhammerInvSeries_monicIrreducible_ne_X F hu
  rw [mul_inv_cancel₀ hq, rescale_one, RingHom.id_apply, hval] at hprod
  -- Group the factors by degree; `e r` matches the fibre over `r` with the polynomials it counts.
  let d (f : {f : MonicIrreducible F // f.val ≠ Polynomial.X}) : ℕ+ :=
    ⟨f.val.val.natDegree, f.val.property.2.natDegree_pos⟩
  let e (r : ℕ+) : d ⁻¹' {r} ≃
      (Polynomial.monicIrreduciblesOfDegree F r \ {Polynomial.X} : Set (Polynomial F)) :=
    ((Equiv.subtypeSubtypeComm (q := fun f : MonicIrreducible F ↦ f.val.natDegree = r)
      (p' := fun f ↦ f.val.val ≠ Polynomial.X) (fun _ _ ↦ Iff.rfl)
      (fun _ _ ↦ PNat.coe_inj.symm)).trans
      ((Polynomial.monicIrreducibleDegreeEquiv F r).subtypeEquiv fun f ↦ by
        rw [Polynomial.monicIrreducibleDegreeEquiv_apply])).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ (· ≠ Polynomial.X))
  have hcard (r : ℕ+) : Nat.card (d ⁻¹' {r}) =
      (Polynomial.monicIrreduciblesOfDegree F r \ {Polynomial.X}).ncard :=
    (Nat.card_congr (e r)).trans (Nat.card_coe_set_eq _)
  have hfin (r : ℕ+) : (d ⁻¹' {r}).Finite :=
    have := (Polynomial.finite_monicIrreduciblesOfDegree F r).sdiff (t := {Polynomial.X})
    have := this.to_subtype
    Set.finite_coe_iff.mp (Finite.of_equiv _ (e r).symm)
  have hgroup := hprod.pow_natCard_fiber (g := d) hfin (F := fun r : ℕ+ ↦
    expand r r.ne_zero (rescale (u ^ (r : ℕ)) (qPochhammerInvSeries (u ^ (r : ℕ)))))
  simp only [hcard] at hgroup
  -- Reindex by `n = r - 1`: the positive integer attached to `n` is `n + 1`.
  exact (Equiv.pnatEquivNat.symm.hasProd_iff.mpr hgroup).congr_fun fun n ↦ by
    simp only [Function.comp_apply, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe,
      Nat.succ_eq_add_one]

/-- **The product formula for `(1 - X)⁻¹` as a double product** (Stanley, Corollary 1.10.11(a),
with the exponent corrected). Over a finite field with `q` elements, let `β*(n)` be the number of
monic irreducible polynomials of degree `n` other than `X`. Over a normed field `𝕜` of
characteristic zero with `‖q⁻¹‖ < 1`, such as `ℝ`,
`(1 - X)⁻¹ = ∏_{n ≥ 1} ∏_{r ≥ 1} (1 - q ^ (-r n) Xⁿ) ^ (-β*(n))`, the outer product converging
coefficientwise; the factors are indexed by `n - 1` and `r - 1`. The statement records only the
outer product: each inner `∏'` converges coefficientwise to `U_{q⁻ⁿ}(q⁻ⁿ Xⁿ)` by
`TauCeti.hasProd_inv_one_sub_pow_mul_C_mul_X_pow`. -/
theorem hasProd_tprod_inv_one_sub_X {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜]
    (hq : ‖(Nat.card F : 𝕜)⁻¹‖ < 1) :
    HasProd (fun n : ℕ ↦ (∏' r : ℕ,
        (1 - C (((Nat.card F : 𝕜)⁻¹ ^ (n + 1)) ^ (r + 1)) * X ^ (n + 1) : 𝕜⟦X⟧)⁻¹) ^
        (Polynomial.monicIrreduciblesOfDegree F (n + 1) \ {Polynomial.X}).ncard)
      (1 - X : 𝕜⟦X⟧)⁻¹ := by
  refine (hasProd_inv_one_sub_X F 𝕜).congr_fun fun n ↦ ?_
  have hu : ‖(Nat.card F : 𝕜)⁻¹ ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq n.succ_ne_zero
  have h := hasProd_inv_one_sub_pow_mul_C_mul_X_pow hu 1 n.succ_ne_zero
  simp only [mul_one] at h
  rw [h.tprod_eq]

end TauCeti
