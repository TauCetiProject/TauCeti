/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner
import TauCeti.LinearAlgebra.BilinearForm.Dual.Family

/-!
# Skewing for the deformed Hall inner products

Let `R` be a `ℚ`-algebra and `c : ℕ → R` a weight on the part sizes, with its form
`⟨p_μ, p_ν⟩_c = δ_(μν) z_μ ∏ᵢ c(μᵢ)` on the ring `Λ_R` of symmetric functions
(`TauCeti.SymmetricFunction.weightedHallInner`). This file studies an adjoint `f^⊥_c` of
multiplication by a symmetric function `f` for this form,

`⟨f^⊥_c g, h⟩_c = ⟨g, f h⟩_c`,

which is the only one when every weight `c(r)`, `r ≥ 1`, is a non-zero-divisor.

Let `psumScale c` be the algebra endomorphism `pᵣ ↦ c(r) pᵣ` of `Λ_R`. Since
`⟨x, y⟩_c = ⟨x, psumScale c y⟩`, the operator `f^⊥_c` is the skewing operator `(psumScale c f)^⊥`
for the Hall inner product. In particular `f ↦ f^⊥_c` is an algebra homomorphism, and
`pᵣ^⊥_c = c(r) pᵣ^⊥`.

For the weight `c(r) = (1 - qʳ) / (1 - tʳ)` these are the operators that define Macdonald's skew
functions. If `(P_λ)` and `(Q_λ)` are bases of `Λ` dual to each other for the `(q, t)`-scalar
product, then `P_(λ/μ) = Q_μ^⊥_c P_λ` and `Q_(λ/μ) = P_μ^⊥_c Q_λ`. The statements below hold for any
basis `(bᵢ)` of `Λ_R` and any family `(b'ᵢ)` dual to it, so none of them needs the construction of
the Macdonald functions:

* the coordinates of `f^⊥_c g` at `(bᵢ)` are the numbers `⟨g, f b'ᵢ⟩_c`. For `f = P_μ` and `g = Q_λ`
  this reads `Q_(λ/μ) = ∑_ν ⟨Q_λ, P_μ P_ν⟩ Q_ν`, whose coefficients are the structure constants of
  the product in the basis `(P_λ)`;
* `Δ x = ∑ᵢ bᵢ ⊗ b'ᵢ^⊥_c x`. As `Δ` is the substitution of a disjoint union of two alphabets,
  this is the addition formula `Q_λ(x, z) = ∑_μ Q_μ(x) Q_(λ/μ)(z)`, and likewise for `P`. Since
  `Δ` is cocommutative, the alphabets `x` and `z` may be exchanged.

No claim is made that the structure constants are integers or positive.

## Main definitions

* `TauCeti.SymmetricFunction.weightedSkew c`: the algebra homomorphism `f ↦ f^⊥_c` from `Λ_R` to
  `Module.End R Λ_R`.
* `TauCeti.SymmetricFunction.macdonaldSkew q t`: its case `c(r) = (1 - qʳ) / (1 - tʳ)`.

## Main results

* `TauCeti.SymmetricFunction.weightedHallInner_weightedSkew`,
  `TauCeti.SymmetricFunction.eq_weightedSkew_iff`: `⟨f^⊥_c g, h⟩_c = ⟨g, f h⟩_c`, and this
  determines `f^⊥_c` when every weight `c(r)`, `r ≥ 1`, is a non-zero-divisor.
* `TauCeti.SymmetricFunction.weightedSkew_of_stablePsum`: `pᵣ^⊥_c = c(r) pᵣ^⊥`.
* `TauCeti.SymmetricFunction.weightedSkew_of_of_apply_eq_zero`: `f^⊥_c` lowers degrees by the degree
  of `f`.
* `TauCeti.SymmetricFunction.counit_weightedSkew_apply`,
  `TauCeti.SymmetricFunction.comul_weightedSkew_apply_eq_rTensor`,
  `TauCeti.SymmetricFunction.comul_weightedSkew_apply_eq_lTensor`: `ε(f^⊥_c x) = ⟨f, x⟩_c`, and `Δ`
  commutes with `f^⊥_c` in either factor.
* `TauCeti.SymmetricFunction.repr_weightedSkew`: the coordinates of `f^⊥_c g`.
* `TauCeti.SymmetricFunction.comul_eq_sum_tmul_weightedSkew`,
  `TauCeti.SymmetricFunction.comul_of_eq_sum_tmul_weightedSkew`: `Δ x = ∑ᵢ bᵢ ⊗ b'ᵢ^⊥_c x`, with the
  range of summation made explicit for homogeneous `x` and homogeneous `b'ᵢ`.
* `TauCeti.SymmetricFunction.macdonaldHallInner_macdonaldSkew`,
  `TauCeti.SymmetricFunction.eq_macdonaldSkew_iff`,
  `TauCeti.SymmetricFunction.macdonaldSkew_of_of_apply_eq_zero`,
  `TauCeti.SymmetricFunction.counit_macdonaldSkew_apply`,
  `TauCeti.SymmetricFunction.comul_macdonaldSkew_apply_eq_rTensor`,
  `TauCeti.SymmetricFunction.comul_macdonaldSkew_apply_eq_lTensor`,
  `TauCeti.SymmetricFunction.repr_macdonaldSkew`,
  `TauCeti.SymmetricFunction.comul_of_eq_sum_tmul_macdonaldSkew`: the same for the
  `(q, t)`-scalar product.
* `TauCeti.SymmetricFunction.macdonaldSkew_self`: for `q = t` not a root of unity these are the
  skewing operators of the Hall inner product.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 7, (7.1)–(7.9): the skew functions `P_(λ/μ)` and `Q_(λ/μ)`, their expansions, and the
  addition formulas; Chapter I, Section 5, Example 3: the adjoint `f^⊥` for the Hall inner product.
-/

public section

open DirectSum TensorProduct

namespace TauCeti.SymmetricFunction

/-! ### The skewing operators for a general weight -/

section Weighted

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The skewing operators for the weighted Hall inner product**: the algebra homomorphism sending
a symmetric function `f` to the Hall skewing operator of `psumScale c f`. This is an adjoint
`f^⊥_c` of multiplication by `f` for `⟨·, ·⟩_c`
(`TauCeti.SymmetricFunction.weightedHallInner_weightedSkew`), and the only one when every weight
`c(r)`, `r ≥ 1`, is a non-zero-divisor (`TauCeti.SymmetricFunction.eq_weightedSkew_iff`). -/
noncomputable def weightedSkew (c : ℕ → R) :
    SymmetricFunction R →ₐ[R] Module.End R (SymmetricFunction R) :=
  (skew R).comp (psumScale c)

/-- **`f^⊥_c` is the Hall skewing operator of `psumScale c f`.** -/
theorem weightedSkew_apply (c : ℕ → R) (f : SymmetricFunction R) :
    weightedSkew c f = skew R (psumScale c f) :=
  (rfl)

/-- **`f^⊥_c` is an adjoint of multiplication by `f`**: `⟨f^⊥_c g, h⟩_c = ⟨g, f h⟩_c`. -/
@[simp]
theorem weightedHallInner_weightedSkew (c : ℕ → R) (f g h : SymmetricFunction R) :
    weightedHallInner R c (weightedSkew c f g) h = weightedHallInner R c g (f * h) := by
  rw [← hallInner_psumScale_right, weightedSkew_apply, hallInner_skew, ← map_mul (psumScale c),
    hallInner_psumScale_right]

/-- **Adjointness determines `f^⊥_c`** when every weight `c(r)`, `r ≥ 1`, is a non-zero-divisor: an
endomorphism `φ` of `Λ_R` is `f^⊥_c` exactly when `⟨φ g, h⟩_c = ⟨g, f h⟩_c` for all `g` and `h`. -/
theorem eq_weightedSkew_iff {c : ℕ → R} (hc : ∀ r, 0 < r → c r ∈ nonZeroDivisors R)
    {f : SymmetricFunction R} {φ : Module.End R (SymmetricFunction R)} :
    φ = weightedSkew c f ↔
      ∀ g h, weightedHallInner R c (φ g) h = weightedHallInner R c g (f * h) := by
  refine ⟨fun hφ g h => hφ ▸ weightedHallInner_weightedSkew c f g h, fun hφ => ?_⟩
  refine LinearMap.ext fun g => LinearMap.ker_eq_bot.mp
    (nondegenerate_weightedHallInner hc).ker_eq_bot (LinearMap.ext fun h => ?_)
  rw [hφ, weightedHallInner_weightedSkew]

/-- **`f^⊥_c` depends only on the weights of positive part sizes.** -/
theorem weightedSkew_congr {c c' : ℕ → R} (h : ∀ r, 0 < r → c r = c' r) :
    weightedSkew c = weightedSkew c' := by
  rw [weightedSkew, psumScale_congr h, weightedSkew]

/-- **The weight `1` gives the skewing operators of the Hall inner product.** -/
@[simp]
theorem weightedSkew_one : weightedSkew (fun _ => (1 : R)) = skew R := by
  rw [weightedSkew, psumScale_one, AlgHom.comp_id]

/-- **Skewing by a power sum**: `pᵣ^⊥_c = c(r) pᵣ^⊥` for `r ≥ 1`. -/
@[simp]
theorem weightedSkew_of_stablePsum (c : ℕ → R) {r : ℕ} (hr : r ≠ 0) :
    weightedSkew c (of _ r (stablePsum R hr)) = c r • skew R (of _ r (stablePsum R hr)) := by
  rw [weightedSkew_apply, psumScale_of_stablePsum, map_smul]

/-- **The operators `f^⊥_c` commute with each other.** -/
theorem commute_weightedSkew (c : ℕ → R) (f g : SymmetricFunction R) :
    Commute (weightedSkew c f) (weightedSkew c g) :=
  (Commute.all f g).map (weightedSkew c)

/-- **The counit of a skewed symmetric function**: `ε(f^⊥_c x) = ⟨f, x⟩_c`. -/
@[simp]
theorem counit_weightedSkew_apply (c : ℕ → R) (f x : SymmetricFunction R) :
    Coalgebra.counit (R := R) (weightedSkew c f x) = weightedHallInner R c f x := by
  rw [weightedSkew_apply, counit_skew_apply, hallInner_psumScale_left]

/-- **Skewing commutes with the coproduct, in the first factor**:
`Δ(f^⊥_c x) = (f^⊥_c ⊗ id)(Δ x)`. -/
theorem comul_weightedSkew_apply_eq_rTensor (c : ℕ → R) (f x : SymmetricFunction R) :
    Coalgebra.comul (R := R) (weightedSkew c f x) =
      (weightedSkew c f).rTensor _ (Coalgebra.comul x) := by
  rw [weightedSkew_apply, comul_skew_apply_eq_rTensor]

/-- **Skewing commutes with the coproduct, in the second factor**:
`Δ(f^⊥_c x) = (id ⊗ f^⊥_c)(Δ x)`. -/
theorem comul_weightedSkew_apply_eq_lTensor (c : ℕ → R) (f x : SymmetricFunction R) :
    Coalgebra.comul (R := R) (weightedSkew c f x) =
      (weightedSkew c f).lTensor _ (Coalgebra.comul x) := by
  rw [weightedSkew_apply, comul_skew_apply_eq_lTensor]

/-- For `f` of degree `n`, `f^⊥_c` is the Hall skewing operator of a function of degree `n`. -/
private theorem weightedSkew_of (c : ℕ → R) {n : ℕ} (f : stableSymmetricSubmodule R n) :
    weightedSkew c (of _ n f) = skew R (of _ n (psumScale c (of _ n f) n)) := by
  rw [weightedSkew_apply, ← psumScale_of_apply, of_eq_same]

/-- **Skewing by a function of degree `n` lowers degrees by `n`**: for `f` of degree `n` and `g` of
degree `m`, the component of `f^⊥_c g` in degree `k` vanishes unless `k + n = m`. -/
theorem weightedSkew_of_of_apply_eq_zero (c : ℕ → R) {n m k : ℕ}
    (f : stableSymmetricSubmodule R n) (g : stableSymmetricSubmodule R m) (h : k + n ≠ m) :
    weightedSkew c (of _ n f) (of _ m g) k = 0 := by
  rw [weightedSkew_of, skew_of_of_apply_eq_zero _ g h]

/-- **Skewing by a function of larger degree gives zero.** -/
theorem weightedSkew_of_of_eq_zero_of_lt (c : ℕ → R) {n m : ℕ}
    (f : stableSymmetricSubmodule R n) (g : stableSymmetricSubmodule R m) (h : m < n) :
    weightedSkew c (of _ n f) (of _ m g) = 0 := by
  rw [weightedSkew_of, skew_of_of_eq_zero_of_lt _ g h]

/-- **Skewing a homogeneous function gives its component of degree `m - n`**: for `f` of degree `n`
and `g` of degree `m`, the component of `f^⊥_c g` in degree `m - n`, placed back in `Λ_R`, is
`f^⊥_c g`. -/
@[simp]
theorem of_weightedSkew_of_of_apply (c : ℕ → R) {n m : ℕ}
    (f : stableSymmetricSubmodule R n) (g : stableSymmetricSubmodule R m) :
    of _ (m - n) (weightedSkew c (of _ n f) (of _ m g) (m - n)) =
      weightedSkew c (of _ n f) (of _ m g) := by
  rw [weightedSkew_of, of_skew_of_of_apply]

/-! ### Skewing in dual families -/

/-- **The coordinates of a skewed function in a basis with a dual family**: if `(b'ᵢ)` is dual to
the basis `(bᵢ)`, that is `⟨bᵢ, b'ⱼ⟩_c = δ_(ij)`, then the coordinate of `f^⊥_c g` at `bᵢ` is
`⟨g, f b'ᵢ⟩_c`. -/
theorem repr_weightedSkew {ι : Type*} [DecidableEq ι] {c : ℕ → R}
    {b : Module.Basis ι R (SymmetricFunction R)} {b' : ι → SymmetricFunction R}
    (hb : ∀ i j, weightedHallInner R c (b i) (b' j) = if i = j then 1 else 0)
    (f g : SymmetricFunction R) (i : ι) :
    b.repr (weightedSkew c f g) i = weightedHallInner R c g (f * b' i) := by
  rw [b.repr_apply_eq_apply_of_dual hb, weightedHallInner_weightedSkew]

/-- **The coproduct in a pair of dual families**: if `(b'ᵢ)` is dual to the basis `(bᵢ)`, that is
`⟨bᵢ, b'ⱼ⟩_c = δ_(ij)`, then `Δ x = ∑ᵢ bᵢ ⊗ b'ᵢ^⊥_c x`, the sum running over any finite set `S` of
indices outside of which `b'ᵢ^⊥_c x` vanishes. -/
theorem comul_eq_sum_tmul_weightedSkew {ι : Type*} [DecidableEq ι] {c : ℕ → R}
    {b : Module.Basis ι R (SymmetricFunction R)} {b' : ι → SymmetricFunction R}
    (hb : ∀ i j, weightedHallInner R c (b i) (b' j) = if i = j then 1 else 0)
    (x : SymmetricFunction R) {S : Finset ι} (hS : ∀ i ∉ S, weightedSkew c (b' i) x = 0) :
    Coalgebra.comul x = ∑ i ∈ S, b i ⊗ₜ[R] weightedSkew c (b' i) x :=
  comul_eq_sum_tmul_skew (b' := fun i => psumScale c (b' i))
    (fun i j => by rw [hallInner_psumScale_right, hb]) x hS

/-- **The coproduct of a homogeneous symmetric function in a pair of dual families**: let
`(b_μ)` be a basis of `Λ_R` indexed by all partitions, and let `b'_μ`, of degree `|μ|`, satisfy
`⟨b_μ, b'_ν⟩_c = δ_(μν)`. Then `Δ g = ∑_(|μ| ≤ n) b_μ ⊗ b'_μ^⊥_c g` for `g` of degree `n`. -/
theorem comul_of_eq_sum_tmul_weightedSkew {c : ℕ → R}
    {b : Module.Basis (Σ k : ℕ, k.Partition) R (SymmetricFunction R)}
    {b' : ∀ k : ℕ, k.Partition → stableSymmetricSubmodule R k}
    (hb : ∀ μ ν, weightedHallInner R c (b μ) (of _ ν.1 (b' ν.1 ν.2)) = if μ = ν then 1 else 0)
    {n : ℕ} (g : stableSymmetricSubmodule R n) :
    Coalgebra.comul (R := R) (of _ n g : SymmetricFunction R) =
      ∑ k ∈ Finset.range (n + 1), ∑ μ : k.Partition,
        b ⟨k, μ⟩ ⊗ₜ[R] weightedSkew c (of _ k (b' k μ)) (of _ n g) := by
  rw [comul_eq_sum_tmul_weightedSkew hb _
    (S := (Finset.range (n + 1)).sigma fun _ => Finset.univ) fun μ hμ => ?_, Finset.sum_sigma]
  exact weightedSkew_of_of_eq_zero_of_lt c _ g (by simpa using hμ)

end Weighted

/-! ### The skewing operators for the `(q, t)`-scalar product -/

section Macdonald

variable {F : Type*} [Field F] [CharZero F]

/-- **The skewing operators for Macdonald's `(q, t)`-scalar product**: the algebra homomorphism
sending `f` to an adjoint of multiplication by `f` for `⟨·, ·⟩_(q,t)`
(`TauCeti.SymmetricFunction.macdonaldHallInner_macdonaldSkew`), the case
`c(r) = (1 - qʳ) / (1 - tʳ)` of `TauCeti.SymmetricFunction.weightedSkew`, where the convention
`x / 0 = 0` makes the weight zero when `tʳ = 1`. It is the only adjoint when neither `q` nor `t` is
a root of unity (`TauCeti.SymmetricFunction.eq_macdonaldSkew_iff`). When `(P_λ)` and `(Q_λ)`
are dual bases for `⟨·, ·⟩_(q,t)`, Macdonald's skew functions are
`P_(λ/μ) = macdonaldSkew q t Q_μ P_λ` and `Q_(λ/μ) = macdonaldSkew q t P_μ Q_λ`. -/
noncomputable def macdonaldSkew (q t : F) :
    SymmetricFunction F →ₐ[F] Module.End F (SymmetricFunction F) :=
  weightedSkew fun r => (1 - q ^ r) / (1 - t ^ r)

/-- The skewing operators for the `(q, t)`-scalar product are those for the weight
`c(r) = (1 - qʳ) / (1 - tʳ)`. -/
theorem macdonaldSkew_def (q t : F) :
    macdonaldSkew q t = weightedSkew fun r => (1 - q ^ r) / (1 - t ^ r) :=
  (rfl)

/-- **`macdonaldSkew q t f` is an adjoint of multiplication by `f`** for the `(q, t)`-scalar
product. -/
@[simp]
theorem macdonaldHallInner_macdonaldSkew (q t : F) (f g h : SymmetricFunction F) :
    macdonaldHallInner F q t (macdonaldSkew q t f g) h = macdonaldHallInner F q t g (f * h) := by
  rw [macdonaldHallInner_def, macdonaldSkew_def, weightedHallInner_weightedSkew]

/-- **Adjointness determines the skewing operator** when neither `q` nor `t` is a root of unity. -/
theorem eq_macdonaldSkew_iff {q t : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1) (ht : ∀ r, 0 < r → t ^ r ≠ 1)
    {f : SymmetricFunction F} {φ : Module.End F (SymmetricFunction F)} :
    φ = macdonaldSkew q t f ↔
      ∀ g h, macdonaldHallInner F q t (φ g) h = macdonaldHallInner F q t g (f * h) := by
  rw [macdonaldHallInner_def, macdonaldSkew_def]
  exact eq_weightedSkew_iff fun r hr => mem_nonZeroDivisors_of_ne_zero <|
    div_ne_zero (sub_ne_zero.mpr (hq r hr).symm) (sub_ne_zero.mpr (ht r hr).symm)

/-- **Skewing by a power sum**: `pᵣ^⊥ = (1 - qʳ) / (1 - tʳ) pᵣ^⊥`, with the adjoint for the
`(q, t)`-scalar product on the left and for the Hall inner product on the right. -/
@[simp]
theorem macdonaldSkew_of_stablePsum (q t : F) {r : ℕ} (hr : r ≠ 0) :
    macdonaldSkew q t (of _ r (stablePsum F hr)) =
      ((1 - q ^ r) / (1 - t ^ r)) • skew F (of _ r (stablePsum F hr)) :=
  weightedSkew_of_stablePsum _ hr

/-- **For `q = t` not a root of unity these are the Hall skewing operators.** -/
theorem macdonaldSkew_self {q : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1) : macdonaldSkew q q = skew F := by
  rw [macdonaldSkew_def, ← weightedSkew_one]
  exact weightedSkew_congr fun r hr => div_self (sub_ne_zero.mpr (hq r hr).symm)

/-- **The counit of a skewed symmetric function** is a `(q, t)`-scalar product:
`ε(macdonaldSkew q t f x) = ⟨f, x⟩_(q,t)`. -/
@[simp]
theorem counit_macdonaldSkew_apply (q t : F) (f x : SymmetricFunction F) :
    Coalgebra.counit (R := F) (macdonaldSkew q t f x) = macdonaldHallInner F q t f x := by
  rw [macdonaldSkew_def, counit_weightedSkew_apply, macdonaldHallInner_def]

/-- **Skewing commutes with the coproduct, in the first factor**, for the `(q, t)`-scalar
product. -/
theorem comul_macdonaldSkew_apply_eq_rTensor (q t : F) (f x : SymmetricFunction F) :
    Coalgebra.comul (R := F) (macdonaldSkew q t f x) =
      (macdonaldSkew q t f).rTensor _ (Coalgebra.comul x) :=
  comul_weightedSkew_apply_eq_rTensor _ f x

/-- **Skewing commutes with the coproduct, in the second factor**, for the `(q, t)`-scalar
product. -/
theorem comul_macdonaldSkew_apply_eq_lTensor (q t : F) (f x : SymmetricFunction F) :
    Coalgebra.comul (R := F) (macdonaldSkew q t f x) =
      (macdonaldSkew q t f).lTensor _ (Coalgebra.comul x) :=
  comul_weightedSkew_apply_eq_lTensor _ f x

/-- **Skewing by a function of degree `n` lowers degrees by `n`**, for the `(q, t)`-scalar product:
`P_(λ/μ)` and `Q_(λ/μ)` have no component in degrees other than `|λ| - |μ|`. -/
theorem macdonaldSkew_of_of_apply_eq_zero (q t : F) {n m k : ℕ}
    (f : stableSymmetricSubmodule F n) (g : stableSymmetricSubmodule F m) (h : k + n ≠ m) :
    macdonaldSkew q t (of _ n f) (of _ m g) k = 0 :=
  weightedSkew_of_of_apply_eq_zero _ f g h

/-- **Skewing by a function of larger degree gives zero**, for the `(q, t)`-scalar product:
`P_(λ/μ)` and `Q_(λ/μ)` vanish when `|λ| < |μ|`. -/
theorem macdonaldSkew_of_of_eq_zero_of_lt (q t : F) {n m : ℕ}
    (f : stableSymmetricSubmodule F n) (g : stableSymmetricSubmodule F m) (h : m < n) :
    macdonaldSkew q t (of _ n f) (of _ m g) = 0 :=
  weightedSkew_of_of_eq_zero_of_lt _ f g h

/-- **Skewing a homogeneous function gives its component of degree `m - n`**, for the
`(q, t)`-scalar product. -/
@[simp]
theorem of_macdonaldSkew_of_of_apply (q t : F) {n m : ℕ}
    (f : stableSymmetricSubmodule F n) (g : stableSymmetricSubmodule F m) :
    of _ (m - n) (macdonaldSkew q t (of _ n f) (of _ m g) (m - n)) =
      macdonaldSkew q t (of _ n f) (of _ m g) :=
  of_weightedSkew_of_of_apply _ f g

/-- **The expansion of Macdonald's skew functions**: if `(b'ᵢ)` is dual to the basis `(bᵢ)` for the
`(q, t)`-scalar product, then the coordinate of `macdonaldSkew q t f g` at `bᵢ` is
`⟨g, f b'ᵢ⟩_(q,t)`. For `bᵢ = Q_ν`, `b'ᵢ = P_ν`, `f = P_μ` and `g = Q_λ` this is Macdonald's
`Q_(λ/μ) = ∑_ν ⟨Q_λ, P_μ P_ν⟩ Q_ν`. -/
theorem repr_macdonaldSkew {ι : Type*} [DecidableEq ι] {q t : F}
    {b : Module.Basis ι F (SymmetricFunction F)} {b' : ι → SymmetricFunction F}
    (hb : ∀ i j, macdonaldHallInner F q t (b i) (b' j) = if i = j then 1 else 0)
    (f g : SymmetricFunction F) (i : ι) :
    b.repr (macdonaldSkew q t f g) i = macdonaldHallInner F q t g (f * b' i) := by
  rw [macdonaldHallInner_def] at hb ⊢
  exact repr_weightedSkew hb f g i

/-- **The addition formula for Macdonald's skew functions**: let `(b_μ)` be a basis of `Λ_F` indexed
by all partitions, and let `b'_μ`, of degree `|μ|`, satisfy `⟨b_μ, b'_ν⟩_(q,t) = δ_(μν)`. Then
`Δ g = ∑_(|μ| ≤ n) b_μ ⊗ macdonaldSkew q t b'_μ g` for `g` of degree `n`. For `b_μ = Q_μ`,
`b'_μ = P_μ` and `g = Q_λ` this is `Q_λ(x, z) = ∑_μ Q_μ(x) Q_(λ/μ)(z)`. -/
theorem comul_of_eq_sum_tmul_macdonaldSkew {q t : F}
    {b : Module.Basis (Σ k : ℕ, k.Partition) F (SymmetricFunction F)}
    {b' : ∀ k : ℕ, k.Partition → stableSymmetricSubmodule F k}
    (hb : ∀ μ ν, macdonaldHallInner F q t (b μ) (of _ ν.1 (b' ν.1 ν.2)) = if μ = ν then 1 else 0)
    {n : ℕ} (g : stableSymmetricSubmodule F n) :
    Coalgebra.comul (R := F) (of _ n g : SymmetricFunction F) =
      ∑ k ∈ Finset.range (n + 1), ∑ μ : k.Partition,
        b ⟨k, μ⟩ ⊗ₜ[F] macdonaldSkew q t (of _ k (b' k μ)) (of _ n g) := by
  rw [macdonaldHallInner_def] at hb
  exact comul_of_eq_sum_tmul_weightedSkew hb g

end Macdonald

end TauCeti.SymmetricFunction
