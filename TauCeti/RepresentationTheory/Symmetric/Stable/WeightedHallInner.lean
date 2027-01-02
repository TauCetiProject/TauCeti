/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.BigOperators.Multiset.PowSum
import TauCeti.Algebra.Field.Hom
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PsumScale.Basic

/-!
# Deformations of the Hall inner product by power-sum weights

Over a `ℚ`-algebra `R` the power-sum products `p_μ`, over all partitions `μ` of all degrees, form a
basis of the ring `Λ_R` of symmetric functions (`TauCeti.SymmetricFunction.psumPartBasis`), and the
Hall inner product is diagonal in it, `⟨p_μ, p_ν⟩ = δ_(μν) z_μ`
(`TauCeti.SymmetricFunction.hallInner_psumPartBasis`). For a weight `c : ℕ → R` on the part sizes,
`TauCeti.SymmetricFunction.weightedHallInner R c` is the symmetric bilinear form on `Λ_R` with

`⟨p_μ, p_ν⟩_c = δ_(μν) z_μ ∏ᵢ c(μᵢ)`.

It is the weighted bilinear form `Module.Basis.weightedToDual` of the power-sum basis, and depends
only on the weights `c(r)` of the positive part sizes `r`. The constant weight `1` gives back the
Hall inner product, and symmetric functions of different degrees stay orthogonal. If every weight
`c(r)`, `r ≥ 1`, is a non-zero-divisor the form is nondegenerate, and over a linearly ordered ring
it is positive definite when the weights are positive.

Two weights give the scalar products of Macdonald's theory:

* `TauCeti.SymmetricFunction.macdonaldHallInner F q t`, over a field `F` of characteristic zero,
  for `c(r) = (1 - qʳ) / (1 - tʳ)` (when `tʳ = 1` the convention `x / 0 = 0` makes the weight
  `c(r)` zero). For generic `q` and `t`, for instance over `ℚ(q, t)`, it is Macdonald's scalar
  product `⟨p_λ, p_μ⟩_(q,t)`, for which the Macdonald functions `P_λ(q, t)` are orthogonal. It is
  nondegenerate when neither `q` nor `t` is a root of unity, it is the Hall inner product for
  `q = t` when `q` is not a root of unity, and over a linearly ordered field it is positive definite
  when `|q| < 1` and `|t| < 1`.
* `TauCeti.SymmetricFunction.jackHallInner R α` for the constant weight `c(r) = α`:
  `⟨p_λ, p_μ⟩_α = δ_(λμ) z_λ α^ℓ(λ)`. For generic `α`, for instance over `ℚ(α)`, the Jack
  functions `P_λ^(α)` are orthogonal for it. It is nondegenerate when `α` is a non-zero-divisor and
  positive definite for `α > 0`.

In the `simp` normal form the power-sum products are written `of _ n (stablePsumPart R μ)`, and the
values of the forms on them are given by
`TauCeti.SymmetricFunction.weightedHallInner_of_stablePsumPart_of_stablePsumPart` in a single
degree and by `TauCeti.SymmetricFunction.weightedHallInner_of_of_of_ne` across different degrees.

## Main definitions

* `TauCeti.SymmetricFunction.weightedHallInner R c`: the form `⟨p_μ, p_ν⟩_c = δ_(μν) z_μ ∏ᵢ c(μᵢ)`.
* `TauCeti.SymmetricFunction.macdonaldHallInner F q t`: the `(q, t)`-scalar product.
* `TauCeti.SymmetricFunction.jackHallInner R α`: the `α`-scalar product.

## Main results

* `TauCeti.SymmetricFunction.weightedHallInner_psumPartBasis`,
  `TauCeti.SymmetricFunction.weightedHallInner_of_stablePsumPart_of_stablePsumPart`: the power
  sums are orthogonal, with `⟨p_μ, p_μ⟩_c = z_μ ∏ᵢ c(μᵢ)`.
* `TauCeti.SymmetricFunction.weightedHallInner_of_of_of_ne`: symmetric functions of different
  degrees are orthogonal.
* `TauCeti.SymmetricFunction.weightedHallInner_of_of`: in degree `n` the form is the weighted
  bilinear form of the basis `TauCeti.stablePsumPartBasis`.
* `TauCeti.SymmetricFunction.weightedHallInner_of_stablePsum_of_stablePsum`:
  `⟨p_m, p_n⟩_c = δ_(mn) n c(n)`.
* `TauCeti.SymmetricFunction.weightedHallInner_pow_mul_of_of`: multiplying the weights by `aʳ`
  multiplies the form on symmetric functions of degree `n` by `aⁿ`.
* `TauCeti.SymmetricFunction.weightedHallInner_congr`: the form depends only on the weights of
  positive part sizes.
* `TauCeti.SymmetricFunction.weightedHallInner_one`: the weight `1` gives the Hall inner product.
* `TauCeti.SymmetricFunction.weightedHallInner_zero_of_of`: the form of weight `0` vanishes in
  positive degree.
* `TauCeti.SymmetricFunction.weightedHallInner_psumScale_left`,
  `TauCeti.SymmetricFunction.weightedHallInner_psumScale_right`,
  `TauCeti.SymmetricFunction.hallInner_psumScale_left`,
  `TauCeti.SymmetricFunction.hallInner_psumScale_right`: scaling the power sums by a weight `c'`
  (`TauCeti.SymmetricFunction.psumScale`) on either side multiplies the weights,
  `⟨psumScale c' x, y⟩_c = ⟨x, y⟩_(c c')`; in particular
  `⟨x, y⟩_c = ⟨psumScale c x, y⟩ = ⟨x, psumScale c y⟩`.
* `TauCeti.SymmetricFunction.isSymm_weightedHallInner`,
  `TauCeti.SymmetricFunction.nondegenerate_weightedHallInner`,
  `TauCeti.SymmetricFunction.nondegenerate_weightedHallInner_compl₁₂_lof`,
  `TauCeti.SymmetricFunction.posDef_toQuadraticMap_weightedHallInner`: the form is symmetric,
  nondegenerate for non-zero-divisor weights, also in each degree, and positive definite for
  positive weights.
* `TauCeti.SymmetricFunction.macdonaldHallInner_of_stablePsumPart_of_stablePsumPart`,
  `TauCeti.SymmetricFunction.macdonaldHallInner_of_of_of_ne`:
  `⟨p_λ, p_μ⟩_(q,t) = δ_(λμ) z_λ ∏ᵢ (1 - q^λᵢ) / (1 - t^λᵢ)`, and different degrees are orthogonal.
* `TauCeti.SymmetricFunction.macdonaldHallInner_eq_hallInner`: `⟨·, ·⟩_(q,q)` is the Hall inner
  product when `q` is not a root of unity.
* `TauCeti.SymmetricFunction.isSymm_macdonaldHallInner`,
  `TauCeti.SymmetricFunction.nondegenerate_macdonaldHallInner`,
  `TauCeti.SymmetricFunction.nondegenerate_macdonaldHallInner_compl₁₂_lof`,
  `TauCeti.SymmetricFunction.posDef_toQuadraticMap_macdonaldHallInner`: the `(q, t)`-scalar product
  is symmetric, nondegenerate, also in each degree, when neither `q` nor `t` is a root of unity, and
  positive definite for `|q| < 1` and `|t| < 1`.
* `TauCeti.SymmetricFunction.macdonaldHallInner_inv_inv_of_of`: for nonzero `q` and `t`,
  `⟨f, g⟩_(q⁻¹,t⁻¹) = (t / q)ⁿ ⟨f, g⟩_(q,t)` for symmetric functions `f` and `g` of degree `n`.
* `TauCeti.SymmetricFunction.jackHallInner_of_stablePsumPart_of_stablePsumPart`,
  `TauCeti.SymmetricFunction.jackHallInner_of_of_of_ne`,
  `TauCeti.SymmetricFunction.jackHallInner_one`,
  `TauCeti.SymmetricFunction.jackHallInner_zero_of_of`: `⟨p_λ, p_μ⟩_α = δ_(λμ) z_λ α^ℓ(λ)`,
  different degrees are orthogonal, the value `α = 1` is the Hall inner product, and the value
  `α = 0` vanishes in positive degree.
* `TauCeti.SymmetricFunction.isSymm_jackHallInner`,
  `TauCeti.SymmetricFunction.nondegenerate_jackHallInner`,
  `TauCeti.SymmetricFunction.posDef_toQuadraticMap_jackHallInner`: the `α`-scalar product is
  symmetric, nondegenerate when `α` is a non-zero-divisor, and positive definite for `α > 0`.
* `TauCeti.SymmetricFunction.weightedHallInner_map`, `TauCeti.SymmetricFunction.jackHallInner_map`,
  `TauCeti.SymmetricFunction.macdonaldHallInner_map`: the forms commute with changing the
  coefficients.
* `TauCeti.SymmetricFunction.macdonaldHallInner_map_eq_weightedHallInner`: if a ring `A` contains
  weights `c(r)` with `(1 - tʳ) c(r) = 1 - qʳ`, then the `(q, t)`-scalar product of symmetric
  functions with coefficients in `A` is the image of their weighted Hall inner product for `c`,
  when the image of `t` in the field is not a root of unity.

## Implementation notes

The form is `(psumPartBasis R).weightedToDual` for the weights `μ ↦ z_μ ∏ᵢ c(μᵢ)`, so its symmetry,
nondegeneracy and positivity are those of `Module.Basis.weightedToDual`; what is specific to the
symmetric functions is that these weights are non-zero-divisors or positive. The pairing of
single power sums follows `TauCeti.SymmetricFunction.hallInner_of_stablePsum_of_stablePsum`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 1: the scalar product `⟨p_λ, p_μ⟩_(q,t) = δ_(λμ) z_λ ∏ᵢ (1 - q^λᵢ) / (1 - t^λᵢ)` and its
  specialization `q = t` to the Hall inner product; Section 4, (4.14)(iv) and its proof: the
  scaling `⟨f, g⟩_(q⁻¹,t⁻¹) = (t / q)ⁿ ⟨f, g⟩_(q,t)` in degree `n`; Section 10: the scalar product
  `⟨p_λ, p_μ⟩_α = δ_(λμ) z_λ α^ℓ(λ)` of the Jack functions.
-/

public section

namespace TauCeti

namespace SymmetricFunction

open DirectSum

/-! ### The form for a general weight -/

section Weighted

variable (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ}

/-- **The Hall inner product with power-sum weights `c`**: the bilinear form on `Λ_R` in which the
power-sum products are orthogonal with `⟨p_μ, p_μ⟩_c = z_μ ∏ᵢ c(μᵢ)`
(`TauCeti.SymmetricFunction.weightedHallInner_psumPartBasis`). The weight `1` gives the Hall inner
product (`TauCeti.SymmetricFunction.weightedHallInner_one`). -/
noncomputable def weightedHallInner (c : ℕ → R) : LinearMap.BilinForm R (SymmetricFunction R) :=
  (psumPartBasis R).weightedToDual fun μ => (zPart μ.2 : R) * (μ.2.parts.map c).prod

/-- The weighted Hall inner product is the weighted bilinear form of the power-sum basis, for the
weights `μ ↦ z_μ ∏ᵢ c(μᵢ)`. -/
theorem weightedHallInner_def (c : ℕ → R) :
    weightedHallInner R c =
      (psumPartBasis R).weightedToDual fun μ => (zPart μ.2 : R) * (μ.2.parts.map c).prod :=
  (rfl)

variable {R}

/-- **Pairing with a power-sum product on the right reads off a weighted power-sum coordinate**:
`⟨x, p_ν⟩_c = z_ν ∏ᵢ c(νᵢ) x_ν`, where `x_ν` is the coordinate of `x` at `p_ν`. -/
theorem weightedHallInner_psumPartBasis_right (c : ℕ → R) (x : SymmetricFunction R)
    (ν : Σ n : ℕ, n.Partition) :
    weightedHallInner R c x (psumPartBasis R ν) =
      (zPart ν.2 : R) * (ν.2.parts.map c).prod * (psumPartBasis R).repr x ν :=
  (psumPartBasis R).weightedToDual_apply_left _ x ν

/-- **The power-sum basis is orthogonal for the weighted form**:
`⟨p_μ, p_ν⟩_c = δ_(μν) z_μ ∏ᵢ c(μᵢ)`. It is not a `simp` lemma, since
`TauCeti.SymmetricFunction.psumPartBasis_apply` rewrites its left side; the `simp` form is
`TauCeti.SymmetricFunction.weightedHallInner_of_stablePsumPart_of_stablePsumPart`. -/
theorem weightedHallInner_psumPartBasis (c : ℕ → R) (μ ν : Σ n : ℕ, n.Partition) :
    weightedHallInner R c (psumPartBasis R μ) (psumPartBasis R ν) =
      if μ = ν then (zPart μ.2 : R) * (μ.2.parts.map c).prod else 0 :=
  (psumPartBasis R).weightedToDual_apply _ μ ν

/-- **The power sums of degree `n` are orthogonal for the weighted form**:
`⟨p_μ, p_ν⟩_c = δ_(μν) z_μ ∏ᵢ c(μᵢ)` for partitions `μ` and `ν` of `n`. -/
@[simp]
theorem weightedHallInner_of_stablePsumPart_of_stablePsumPart (c : ℕ → R) (μ ν : n.Partition) :
    weightedHallInner R c (of _ n (stablePsumPart R μ)) (of _ n (stablePsumPart R ν)) =
      if μ = ν then (zPart μ : R) * (μ.parts.map c).prod else 0 := by
  simpa using weightedHallInner_psumPartBasis c ⟨n, μ⟩ ⟨n, ν⟩

/-- **The weighted form is symmetric**: `⟨x, y⟩_c = ⟨y, x⟩_c`. -/
theorem weightedHallInner_comm (c : ℕ → R) (x y : SymmetricFunction R) :
    weightedHallInner R c x y = weightedHallInner R c y x :=
  (psumPartBasis R).weightedToDual_comm _ x y

/-- **The weighted form is a symmetric bilinear form.** -/
theorem isSymm_weightedHallInner (c : ℕ → R) : (weightedHallInner R c).IsSymm :=
  (psumPartBasis R).isSymm_weightedToDual _

/-- **The weighted form depends only on the weights of positive part sizes**: the parts of a
partition are positive, so the value `c 0` is never used. -/
theorem weightedHallInner_congr {c c' : ℕ → R} (h : ∀ r, 0 < r → c r = c' r) :
    weightedHallInner R c = weightedHallInner R c' := by
  simp only [weightedHallInner_def]
  refine congrArg _ (funext fun μ => ?_)
  rw [Multiset.map_congr rfl fun r hr => h r (μ.2.parts_pos hr)]

/-- **The weight `1` gives the Hall inner product**: both forms have `⟨p_μ, p_ν⟩ = δ_(μν) z_μ`. -/
@[simp]
theorem weightedHallInner_one : weightedHallInner R (fun _ => 1) = hallInner R :=
  LinearMap.BilinForm.ext_basis (psumPartBasis R) fun μ ν => by
    rw [weightedHallInner_psumPartBasis, hallInner_psumPartBasis]
    simp

/-- **Symmetric functions of different degrees are orthogonal for the weighted form.** -/
@[simp]
theorem weightedHallInner_of_of_of_ne (c : ℕ → R) {m : ℕ} (h : n ≠ m)
    (f : stableSymmetricSubmodule R n) (g : stableSymmetricSubmodule R m) :
    weightedHallInner R c (of _ n f) (of _ m g) = 0 := by
  have key (μ : n.Partition) (ν : m.Partition) : weightedHallInner R c
      (lof R ℕ _ n (stablePsumPart R μ)) (lof R ℕ _ m (stablePsumPart R ν)) = 0 := by
    have hμν : (⟨n, μ⟩ : Σ n : ℕ, n.Partition) ≠ ⟨m, ν⟩ := fun e => h (congrArg Sigma.fst e)
    simpa [ite_eq_right hμν, lof_eq_of] using weightedHallInner_psumPartBasis c ⟨n, μ⟩ ⟨m, ν⟩
  rw [eq_sum_smul_stablePsumPart f, eq_sum_smul_stablePsumPart g, ← lof_eq_of R, ← lof_eq_of R]
  simp [key]

/-- The restriction of the weighted form to degree `n`, as a bilinear form. -/
private theorem weightedHallInner_compl₁₂_lof (c : ℕ → R) (n : ℕ) :
    (weightedHallInner R c).compl₁₂ (lof R ℕ (fun k => stableSymmetricSubmodule R k) n)
      (lof R ℕ (fun k => stableSymmetricSubmodule R k) n) =
      (stablePsumPartBasis R n).weightedToDual fun μ => (zPart μ : R) * (μ.parts.map c).prod :=
  LinearMap.BilinForm.ext_basis (stablePsumPartBasis R n) fun μ ν => by
    rw [LinearMap.compl₁₂_apply, Module.Basis.weightedToDual_apply]
    simp [lof_eq_of]

/-- **The weighted form in degree `n`** is the weighted bilinear form of the power-sum basis of the
symmetric functions of degree `n`, for the weights `μ ↦ z_μ ∏ᵢ c(μᵢ)`. -/
theorem weightedHallInner_of_of (c : ℕ → R) (f g : stableSymmetricSubmodule R n) :
    weightedHallInner R c (of _ n f) (of _ n g) =
      (stablePsumPartBasis R n).weightedToDual
        (fun μ => (zPart μ : R) * (μ.parts.map c).prod) f g := by
  simpa only [LinearMap.compl₁₂_apply, lof_eq_of] using
    LinearMap.congr_fun₂ (weightedHallInner_compl₁₂_lof c n) f g

/-- **The single power sums are orthogonal for the weighted form**: `⟨p_m, p_n⟩_c = δ_(mn) n c(n)`
for positive `m` and `n`, since `z_((n)) = n`. -/
theorem weightedHallInner_of_stablePsum_of_stablePsum (c : ℕ → R) {m : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) :
    weightedHallInner R c (of _ m (stablePsum R hm)) (of _ n (stablePsum R hn)) =
      if m = n then (n : R) * c n else 0 := by
  split_ifs with h
  · subst h
    rw [← stablePsumPart_indiscrete R hm, weightedHallInner_of_stablePsumPart_of_stablePsumPart,
      ite_eq_left rfl, zPart_indiscrete hm, Nat.Partition.indiscrete_parts hm,
      Multiset.map_singleton, Multiset.prod_singleton]
  · exact weightedHallInner_of_of_of_ne c h _ _

/-- **Multiplying the weights by `aʳ` multiplies the form by `aⁿ` in degree `n`**:
`⟨f, g⟩_c' = aⁿ ⟨f, g⟩_c` for symmetric functions `f` and `g` of degree `n`, where
`c'(r) = aʳ c(r)`. -/
theorem weightedHallInner_pow_mul_of_of (a : R) (c : ℕ → R) (f g : stableSymmetricSubmodule R n) :
    weightedHallInner R (fun r => a ^ r * c r) (of _ n f) (of _ n g) =
      a ^ n * weightedHallInner R c (of _ n f) (of _ n g) := by
  -- on the power sums of degree `n`, `∏ᵢ (a^μᵢ c(μᵢ)) = a^(∑ᵢ μᵢ) ∏ᵢ c(μᵢ) = aⁿ ∏ᵢ c(μᵢ)`
  have key (μ ν : n.Partition) :
      weightedHallInner R (fun r => a ^ r * c r) (lof R ℕ _ n (stablePsumPart R μ))
        (lof R ℕ _ n (stablePsumPart R ν)) =
      a ^ n * weightedHallInner R c (lof R ℕ _ n (stablePsumPart R μ))
        (lof R ℕ _ n (stablePsumPart R ν)) := by
    simp only [lof_eq_of, weightedHallInner_of_stablePsumPart_of_stablePsumPart,
      Multiset.prod_map_mul, Multiset.prod_map_pow_eq_pow_sum μ.parts fun r => r, Multiset.map_id',
      μ.parts_sum, mul_ite, mul_zero]
    split_ifs <;> ring
  rw [eq_sum_smul_stablePsumPart f, eq_sum_smul_stablePsumPart g, ← lof_eq_of R, ← lof_eq_of R]
  simp [key, Finset.mul_sum, mul_left_comm (a ^ n)]

/-- **The form of weight `0` vanishes in positive degree**, since every partition of `n ≠ 0` has a
part. In degree `0` it is `⟨1, 1⟩ = 1`. -/
@[simp]
theorem weightedHallInner_zero_of_of (hn : n ≠ 0) (f g : stableSymmetricSubmodule R n) :
    weightedHallInner R (fun _ => 0) (of _ n f) (of _ n g) = 0 := by
  rw [weightedHallInner_congr (c' := fun r => 0 ^ r * 1) fun r hr => by simp [hr.ne'],
    weightedHallInner_pow_mul_of_of, zero_pow hn, zero_mul]

/-- If every `c(r)`, `r ≥ 1`, is a non-zero-divisor, then so is every `z_μ ∏ᵢ c(μᵢ)`, since `z_μ` is
a unit in the `ℚ`-algebra `R`. -/
private theorem zPart_mul_prod_mem_nonZeroDivisors {c : ℕ → R}
    (hc : ∀ r, 0 < r → c r ∈ nonZeroDivisors R) (μ : n.Partition) :
    (zPart μ : R) * (μ.parts.map c).prod ∈ nonZeroDivisors R := by
  refine mul_mem ?_ ?_
  · exact (isUnit_natCast_of_ne_zero ℚ (zPart_pos μ).ne').mem_nonZeroDivisors
  · refine Submonoid.multiset_prod_mem _ _ fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    exact hc r (μ.parts_pos hr)

/-- **The weighted form is nondegenerate when the weights are non-zero-divisors.** -/
theorem nondegenerate_weightedHallInner {c : ℕ → R} (hc : ∀ r, 0 < r → c r ∈ nonZeroDivisors R) :
    (weightedHallInner R c).Nondegenerate :=
  (psumPartBasis R).nondegenerate_weightedToDual fun ν =>
    zPart_mul_prod_mem_nonZeroDivisors hc ν.2

/-- **The weighted form is nondegenerate in each degree when the weights are non-zero-divisors.** -/
theorem nondegenerate_weightedHallInner_compl₁₂_lof {c : ℕ → R}
    (hc : ∀ r, 0 < r → c r ∈ nonZeroDivisors R) (n : ℕ) :
    ((weightedHallInner R c).compl₁₂ (lof R ℕ (fun k => stableSymmetricSubmodule R k) n)
      (lof R ℕ (fun k => stableSymmetricSubmodule R k) n)).Nondegenerate := by
  rw [weightedHallInner_compl₁₂_lof]
  exact (stablePsumPartBasis R n).nondegenerate_weightedToDual
    (zPart_mul_prod_mem_nonZeroDivisors hc)

/-- **The weighted form is positive definite when the weights are positive**: over a linearly
ordered `ℚ`-algebra, if `c(r) > 0` for every `r ≥ 1`, then `⟨x, x⟩_c > 0` for every `x ≠ 0`. -/
theorem posDef_toQuadraticMap_weightedHallInner [LinearOrder R] [IsStrictOrderedRing R]
    {c : ℕ → R} (hc : ∀ r, 0 < r → 0 < c r) :
    (LinearMap.BilinMap.toQuadraticMap (weightedHallInner R c)).PosDef :=
  (psumPartBasis R).posDef_toQuadraticMap_weightedToDual fun ν =>
    mul_pos (Nat.cast_pos.mpr (zPart_pos ν.2)) <| Multiset.prod_pos fun a ha => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
      exact hc r (ν.2.parts_pos hr)

/-- **Scaling the power sums on the left multiplies the weights**:
`⟨psumScale c' x, y⟩_c = ⟨x, y⟩_(c c')`. -/
theorem weightedHallInner_psumScale_left (c c' : ℕ → R) (x y : SymmetricFunction R) :
    weightedHallInner R c (psumScale c' x) y = weightedHallInner R (c * c') x y := by
  have h : (weightedHallInner R c).compLeft (psumScale c').toLinearMap =
      weightedHallInner R (c * c') :=
    LinearMap.BilinForm.ext_basis (psumPartBasis R) fun μ ν => by
      simp only [LinearMap.BilinForm.compLeft_apply, AlgHom.toLinearMap_apply,
        psumScale_psumPartBasis, map_smul, LinearMap.smul_apply, weightedHallInner_psumPartBasis,
        Pi.mul_def, Multiset.prod_map_mul, smul_eq_mul]
      split_ifs <;> ring
  exact LinearMap.congr_fun₂ h x y

/-- **Scaling the power sums on the right multiplies the weights**:
`⟨x, psumScale c' y⟩_c = ⟨x, y⟩_(c c')`. -/
theorem weightedHallInner_psumScale_right (c c' : ℕ → R) (x y : SymmetricFunction R) :
    weightedHallInner R c x (psumScale c' y) = weightedHallInner R (c * c') x y := by
  rw [weightedHallInner_comm, weightedHallInner_psumScale_left, weightedHallInner_comm]

/-- **The weighted Hall inner product is the Hall inner product after scaling the power sums on the
right**: `⟨x, y⟩_c = ⟨x, psumScale c y⟩`. -/
theorem hallInner_psumScale_right (c : ℕ → R) (x y : SymmetricFunction R) :
    hallInner R x (psumScale c y) = weightedHallInner R c x y := by
  rw [← weightedHallInner_one, weightedHallInner_psumScale_right,
    weightedHallInner_congr (c' := c) fun r _ => by simp]

/-- **The weighted Hall inner product is the Hall inner product after scaling the power sums**:
`⟨x, y⟩_c = ⟨psumScale c x, y⟩`. -/
theorem hallInner_psumScale_left (c : ℕ → R) (x y : SymmetricFunction R) :
    hallInner R (psumScale c x) y = weightedHallInner R c x y := by
  rw [hallInner_comm, hallInner_psumScale_right, weightedHallInner_comm]

/-- **Changing the coefficients commutes with the weighted form**:
`⟨f_* x, f_* y⟩_(f ∘ c) = f ⟨x, y⟩_c` for a ring homomorphism `f : R →+* S`. -/
@[simp]
theorem weightedHallInner_map {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (c : ℕ → R)
    (x y : SymmetricFunction R) :
    weightedHallInner S (fun r => f (c r)) (map f x) (map f y) =
      f (weightedHallInner R c x y) := by
  rw [← hallInner_psumScale_left, ← map_psumScale, hallInner_map, hallInner_psumScale_left]

end Weighted

/-! ### The `α`-scalar product of the Jack functions -/

section Jack

variable (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ}

/-- **The `α`-scalar product**: the bilinear form on `Λ_R` with
`⟨p_λ, p_μ⟩_α = δ_(λμ) z_λ α^ℓ(λ)`
(`TauCeti.SymmetricFunction.jackHallInner_of_stablePsumPart_of_stablePsumPart`). It is the weighted
Hall inner product for the constant weight `α`. For generic `α`, for instance over `ℚ(α)`, it is
Macdonald's `α`-scalar product (Chapter VI, (10.1)), for which the Jack functions `P_λ^(α)` are
orthogonal. -/
noncomputable def jackHallInner (α : R) : LinearMap.BilinForm R (SymmetricFunction R) :=
  weightedHallInner R fun _ => α

/-- The `α`-scalar product is the weighted Hall inner product for the constant weight `α`. -/
theorem jackHallInner_def (α : R) : jackHallInner R α = weightedHallInner R fun _ => α :=
  (rfl)

variable {R}

/-- **The power sums are orthogonal for the `α`-scalar product**:
`⟨p_λ, p_μ⟩_α = δ_(λμ) z_λ α^ℓ(λ)`, where `ℓ(λ)` is the number of parts of `λ`. -/
@[simp]
theorem jackHallInner_of_stablePsumPart_of_stablePsumPart (α : R) (μ ν : n.Partition) :
    jackHallInner R α (of _ n (stablePsumPart R μ)) (of _ n (stablePsumPart R ν)) =
      if μ = ν then (zPart μ : R) * α ^ μ.parts.card else 0 := by
  simp [jackHallInner_def]

/-- **Symmetric functions of different degrees are orthogonal for the `α`-scalar product.** -/
@[simp]
theorem jackHallInner_of_of_of_ne (α : R) {m : ℕ} (h : n ≠ m) (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) : jackHallInner R α (of _ n f) (of _ m g) = 0 :=
  weightedHallInner_of_of_of_ne _ h f g

/-- **The `α`-scalar product at `α = 1` is the Hall inner product.** -/
@[simp]
theorem jackHallInner_one : jackHallInner R 1 = hallInner R :=
  weightedHallInner_one

/-- **The `α`-scalar product at `α = 0` vanishes in positive degree.** In degree `0` it is
`⟨1, 1⟩ = 1`. -/
@[simp]
theorem jackHallInner_zero_of_of (hn : n ≠ 0) (f g : stableSymmetricSubmodule R n) :
    jackHallInner R 0 (of _ n f) (of _ n g) = 0 :=
  weightedHallInner_zero_of_of hn f g

/-- **The `α`-scalar product is a symmetric bilinear form.** -/
theorem isSymm_jackHallInner (α : R) : (jackHallInner R α).IsSymm :=
  isSymm_weightedHallInner _

/-- **The `α`-scalar product is nondegenerate when `α` is a non-zero-divisor.** -/
theorem nondegenerate_jackHallInner {α : R} (hα : α ∈ nonZeroDivisors R) :
    (jackHallInner R α).Nondegenerate :=
  nondegenerate_weightedHallInner fun _ _ => hα

/-- **The `α`-scalar product is positive definite for `α > 0`**, over a linearly ordered
`ℚ`-algebra. -/
theorem posDef_toQuadraticMap_jackHallInner [LinearOrder R] [IsStrictOrderedRing R] {α : R}
    (hα : 0 < α) : (LinearMap.BilinMap.toQuadraticMap (jackHallInner R α)).PosDef :=
  posDef_toQuadraticMap_weightedHallInner fun _ _ => hα

/-- **Changing the coefficients commutes with the `α`-scalar product**:
`⟨f_* x, f_* y⟩_(f α) = f ⟨x, y⟩_α` for a ring homomorphism `f : R →+* S`. -/
@[simp]
theorem jackHallInner_map {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (α : R)
    (x y : SymmetricFunction R) :
    jackHallInner S (f α) (map f x) (map f y) = f (jackHallInner R α x y) :=
  weightedHallInner_map f _ x y

end Jack

/-! ### The `(q, t)`-scalar product of the Macdonald functions -/

section Macdonald

variable (F : Type*) [Field F] [CharZero F] {n : ℕ}

/-- **The `(q, t)`-scalar product**: the bilinear form on `Λ_F` with
`⟨p_λ, p_μ⟩_(q,t) = δ_(λμ) z_λ ∏ᵢ (1 - q^λᵢ) / (1 - t^λᵢ)`
(`TauCeti.SymmetricFunction.macdonaldHallInner_of_stablePsumPart_of_stablePsumPart`). It is the
weighted Hall inner product for the weight `c(r) = (1 - qʳ) / (1 - tʳ)`; when `tʳ = 1`, the
convention `x / 0 = 0` makes the weight `c(r)` zero. For generic `q` and `t`, for instance over
`ℚ(q, t)`, it is Macdonald's scalar product (Chapter VI, (1.4)), for which the Macdonald functions
`P_λ(q, t)` are orthogonal. -/
noncomputable def macdonaldHallInner (q t : F) : LinearMap.BilinForm F (SymmetricFunction F) :=
  weightedHallInner F fun r => (1 - q ^ r) / (1 - t ^ r)

/-- The `(q, t)`-scalar product is the weighted Hall inner product for the weight
`c(r) = (1 - qʳ) / (1 - tʳ)`. -/
theorem macdonaldHallInner_def (q t : F) :
    macdonaldHallInner F q t = weightedHallInner F fun r => (1 - q ^ r) / (1 - t ^ r) :=
  (rfl)

variable {F}

/-- **The power sums are orthogonal for the `(q, t)`-scalar product**:
`⟨p_λ, p_μ⟩_(q,t) = δ_(λμ) z_λ ∏ᵢ (1 - q^λᵢ) / (1 - t^λᵢ)`. -/
@[simp]
theorem macdonaldHallInner_of_stablePsumPart_of_stablePsumPart (q t : F) (μ ν : n.Partition) :
    macdonaldHallInner F q t (of _ n (stablePsumPart F μ)) (of _ n (stablePsumPart F ν)) =
      if μ = ν then (zPart μ : F) * (μ.parts.map fun r => (1 - q ^ r) / (1 - t ^ r)).prod
      else 0 :=
  weightedHallInner_of_stablePsumPart_of_stablePsumPart _ μ ν

/-- **Symmetric functions of different degrees are orthogonal for the `(q, t)`-scalar product.** -/
@[simp]
theorem macdonaldHallInner_of_of_of_ne (q t : F) {m : ℕ} (h : n ≠ m)
    (f : stableSymmetricSubmodule F n) (g : stableSymmetricSubmodule F m) :
    macdonaldHallInner F q t (of _ n f) (of _ m g) = 0 :=
  weightedHallInner_of_of_of_ne _ h f g

/-- **The `(q, t)`-scalar product is a symmetric bilinear form.** -/
theorem isSymm_macdonaldHallInner (q t : F) : (macdonaldHallInner F q t).IsSymm :=
  isSymm_weightedHallInner _

omit [CharZero F] in
/-- When neither `q` nor `t` is a root of unity, every weight `(1 - qʳ) / (1 - tʳ)`, `r ≥ 1`, is a
non-zero-divisor. -/
private theorem macdonaldWeight_mem_nonZeroDivisors {q t : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r, 0 < r → t ^ r ≠ 1) (r : ℕ) (hr : 0 < r) :
    (1 - q ^ r) / (1 - t ^ r) ∈ nonZeroDivisors F :=
  mem_nonZeroDivisors_of_ne_zero <|
    div_ne_zero (sub_ne_zero.mpr (hq r hr).symm) (sub_ne_zero.mpr (ht r hr).symm)

/-- **The `(q, t)`-scalar product is nondegenerate when neither `q` nor `t` is a root of unity.** -/
theorem nondegenerate_macdonaldHallInner {q t : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r, 0 < r → t ^ r ≠ 1) : (macdonaldHallInner F q t).Nondegenerate :=
  nondegenerate_weightedHallInner (macdonaldWeight_mem_nonZeroDivisors hq ht)

/-- **The `(q, t)`-scalar product is nondegenerate in each degree when neither `q` nor `t` is a root
of unity.** -/
theorem nondegenerate_macdonaldHallInner_compl₁₂_lof {q t : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r, 0 < r → t ^ r ≠ 1) (n : ℕ) :
    ((macdonaldHallInner F q t).compl₁₂ (lof F ℕ (fun k => stableSymmetricSubmodule F k) n)
      (lof F ℕ (fun k => stableSymmetricSubmodule F k) n)).Nondegenerate :=
  nondegenerate_weightedHallInner_compl₁₂_lof (macdonaldWeight_mem_nonZeroDivisors hq ht) n

/-- **The `(q, q)`-scalar product is the Hall inner product** when `q` is not a root of unity, since
then every weight `(1 - qʳ) / (1 - qʳ)`, `r ≥ 1`, is `1`. -/
theorem macdonaldHallInner_eq_hallInner {q : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1) :
    macdonaldHallInner F q q = hallInner F := by
  rw [← weightedHallInner_one, macdonaldHallInner_def]
  exact weightedHallInner_congr fun r hr => div_self (sub_ne_zero.mpr (hq r hr).symm)

/-- **The `(q, t)`-scalar product is positive definite for `|q| < 1` and `|t| < 1`**, over a
linearly ordered field: every weight `(1 - qʳ) / (1 - tʳ)`, `r ≥ 1`, is then positive. -/
theorem posDef_toQuadraticMap_macdonaldHallInner [LinearOrder F] [IsStrictOrderedRing F]
    {q t : F} (hq : |q| < 1) (ht : |t| < 1) :
    (LinearMap.BilinMap.toQuadraticMap (macdonaldHallInner F q t)).PosDef := by
  have h {s : F} (hs : |s| < 1) {r : ℕ} (hr : 0 < r) : 0 < 1 - s ^ r :=
    sub_pos.mpr <| (le_abs_self _).trans_lt <| (abs_pow s r).symm ▸
      pow_lt_one₀ (abs_nonneg s) hs hr.ne'
  exact posDef_toQuadraticMap_weightedHallInner fun r hr => div_pos (h hq hr) (h ht hr)

/-- **Inverting both parameters scales the `(q, t)`-scalar product by `(t / q)ⁿ` in degree `n`**:
`⟨f, g⟩_(q⁻¹,t⁻¹) = (t / q)ⁿ ⟨f, g⟩_(q,t)` for nonzero `q` and `t` and symmetric functions `f` and
`g` of degree `n`, since `(1 - q⁻ʳ) / (1 - t⁻ʳ) = (t / q)ʳ (1 - qʳ) / (1 - tʳ)`. -/
theorem macdonaldHallInner_inv_inv_of_of {q t : F} (hq : q ≠ 0) (ht : t ≠ 0)
    (f g : stableSymmetricSubmodule F n) :
    macdonaldHallInner F q⁻¹ t⁻¹ (of _ n f) (of _ n g) =
      (t / q) ^ n * macdonaldHallInner F q t (of _ n f) (of _ n g) := by
  have h {s : F} (hs : s ≠ 0) (r : ℕ) : 1 - s⁻¹ ^ r = -(s ^ r)⁻¹ * (1 - s ^ r) := by
    rw [inv_pow]
    field_simp [pow_ne_zero r hs]
    ring
  have hw : (fun r : ℕ => (1 - q⁻¹ ^ r) / (1 - t⁻¹ ^ r)) =
      fun r => (t / q) ^ r * ((1 - q ^ r) / (1 - t ^ r)) := funext fun r => by
    rw [h hq, h ht, mul_div_mul_comm, neg_div_neg_eq, inv_div_inv, div_pow]
  rw [macdonaldHallInner_def, hw, weightedHallInner_pow_mul_of_of, macdonaldHallInner_def]

/-- **Changing the coefficients commutes with the `(q, t)`-scalar product**:
`⟨f_* x, f_* y⟩_(f q, f t) = f ⟨x, y⟩_(q,t)` for a homomorphism of fields `f : F →+* L`. -/
@[simp]
theorem macdonaldHallInner_map {L : Type*} [Field L] [CharZero L] (f : F →+* L) (q t : F)
    (x y : SymmetricFunction F) :
    macdonaldHallInner L (f q) (f t) (map f x) (map f y) = f (macdonaldHallInner F q t x y) := by
  simp only [macdonaldHallInner_def, ← weightedHallInner_map, map_div₀, map_sub, map_one, map_pow]

/-- **The `(q, t)`-scalar product over a ring containing its weights**: let `q`, `t` and `c(r)`,
`r ≥ 1`, be elements of a `ℚ`-algebra `A` with `(1 - tʳ) c(r) = 1 - qʳ`, and let `f : A →+* F` be a
homomorphism to a field for which `f(t)` is not a root of unity. Then the `(f q, f t)`-scalar
product of symmetric functions with coefficients in `A` is the image under `f` of an element of `A`,
their weighted Hall inner product for the weight `c`. -/
theorem macdonaldHallInner_map_eq_weightedHallInner {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : A →+* F) {q t : A} {c : ℕ → A} (hc : ∀ r, 0 < r → (1 - t ^ r) * c r = 1 - q ^ r)
    (ht : ∀ r, 0 < r → f t ^ r ≠ 1) (x y : SymmetricFunction A) :
    macdonaldHallInner F (f q) (f t) (map f x) (map f y) = f (weightedHallInner A c x y) := by
  rw [← weightedHallInner_map, macdonaldHallInner_def]
  exact LinearMap.congr_fun₂ (weightedHallInner_congr fun r hr =>
    (f.map_eq_one_sub_pow_div_one_sub_pow ((mul_comm _ _).trans (hc r hr)) (ht r hr)).symm) _ _

end Macdonald

end SymmetricFunction

end TauCeti
