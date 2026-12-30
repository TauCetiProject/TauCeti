/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.SelfDual
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Comul
import TauCeti.LinearAlgebra.BilinearForm.Dual.Family

/-!
# The adjoint of multiplication on the symmetric functions

For a symmetric function `f` the **skewing operator** `f^⊥` on the ring `Λ_R` of symmetric
functions is `f^⊥ g = (⟨f, ·⟩ ⊗ id)(Δ g)`, with `Δ` the comultiplication and `⟨·, ·⟩` the Hall
inner product. Since `Δ` is adjoint to the multiplication
(`TauCeti.SymmetricFunction.hallInner_mul`), `f^⊥` is the adjoint of multiplication by `f`:
`⟨f^⊥ g, h⟩ = ⟨g, f h⟩`, and this property determines it, the Hall inner product being
nondegenerate.

Every property of `f ↦ f^⊥` below is read off this adjointness. It is an algebra homomorphism
from `Λ_R` to the endomorphisms of `Λ_R` (`TauCeti.SymmetricFunction.skew`), whose image commutes
since `Λ_R` is commutative. It lowers degrees by `n` for `f` of degree `n`. It satisfies the
Leibniz rule `f^⊥(g h) = ∑ (f₁^⊥ g)(f₂^⊥ h)` for `Δ f = ∑ f₁ ⊗ f₂`, because `Δ` is
multiplicative. For a primitive `f`, such as a power sum `p_n` with `n ≥ 1`, this makes `f^⊥` a
derivation. For primitive `f` and `p`, moreover, `f^⊥ p = ⟨f, p⟩`, so the commutator of `f^⊥`
with multiplication by `p` is multiplication by the scalar `⟨f, p⟩`. Since the involution `ω` is
a ring automorphism and an isometry, it conjugates `f^⊥` into `(ω f)^⊥`. Since `f^⊥` is the matrix
coefficient map of `⟨f, ·⟩` for `Λ_R` as a comodule over itself, coassociativity gives
`Δ(f^⊥ x) = (f^⊥ ⊗ id)(Δ x)`, and by cocommutativity also `(id ⊗ f^⊥)(Δ x)`, while
`ε(f^⊥ x) = ⟨f, x⟩`.

Since `Δ(h_n) = ∑_(a + b = n) h_a ⊗ h_b`, skewing `h_n` gives `f^⊥ h_n = ∑ ⟨f, h_a⟩ h_b`, and
likewise for `e_n`. The `h_a` are orthonormal, as are the `e_a`, while `⟨e_a, h_b⟩ = δ_(ab)` for
`a ≤ 1` and vanishes for `a ≥ 2`. This gives `h_i^⊥ h_n = h_(n - i)`, `e_i^⊥ e_n = e_(n - i)`, and
`e_i^⊥ h_n = h_(n - i)`, `h_i^⊥ e_n = e_(n - i)` for `i ≤ 1` and `0` for `i ≥ 2`, with
`h_k = e_k = 0` for `k < 0` (`TauCeti.SymmetricFunction.hsymmInt`,
`TauCeti.SymmetricFunction.esymmInt`). Written as the operator identity
`f^⊥ ∘ x = ∑ (f₁^⊥ x) ∘ f₂^⊥`, the Leibniz rule turns these values into commutation rules between
skewing and multiplication:
`h_m^⊥ ∘ h_n = ∑_(k ≥ 0) h_(n - k) ∘ h_(m - k)^⊥` and, for `m ≥ 1`,
`e_m^⊥ ∘ h_n = h_n ∘ e_m^⊥ + h_(n - 1) ∘ e_(m - 1)^⊥`, together with their images
`e_m^⊥ ∘ e_n = ∑_(k ≥ 0) e_(n - k) ∘ e_(m - k)^⊥` and
`h_m^⊥ ∘ e_n = e_n ∘ h_m^⊥ + e_(n - 1) ∘ h_(m - 1)^⊥` under `ω`. Here `h_j` and `e_j` on the left
of a composition stand for multiplication by them.

Finally, since `⟨h_ρ, m_μ⟩ = δ_(ρμ)`, skewing a monomial symmetric function `m_μ` by `h_k`, for
`k ≥ 1`, removes one part `k` from `μ`: `h_k^⊥ m_μ = m_ν` when the parts of `μ` are those of `ν`
together with one part `k`, and `h_k^⊥ m_μ = 0` when `μ` has no part `k`.

## Main definitions

* `TauCeti.SymmetricFunction.skew R`: the algebra homomorphism `f ↦ f^⊥` from `Λ_R` to
  `Module.End R Λ_R`.

## Main results

* `TauCeti.SymmetricFunction.skew_apply`: `f^⊥ g = (⟨f, ·⟩ ⊗ id)(Δ g)`.
* `TauCeti.SymmetricFunction.hallInner_skew`: `⟨f^⊥ g, h⟩ = ⟨g, f h⟩`.
* `TauCeti.SymmetricFunction.eq_skew_iff`: an endomorphism `φ` is `f^⊥` exactly when
  `⟨φ g, h⟩ = ⟨g, f h⟩` for all `g` and `h`.
* `TauCeti.SymmetricFunction.commute_skew`: the operators `f^⊥` commute with each other.
* `TauCeti.SymmetricFunction.skew_of_of_apply_eq_zero`: for `f` of degree `n` and `g` of degree
  `m`, `f^⊥ g` has no component in degrees other than `m - n`.
* `TauCeti.SymmetricFunction.skew_of_apply_of_eq_sum`: for `f` of degree `r` and `g` of degree
  `n + r`, `f^⊥ g = ∑_ν ⟨g, f s_ν⟩ s_ν` over the partitions `ν` of `n`.
* `TauCeti.SymmetricFunction.skew_of_of_eq_zero_of_lt`,
  `TauCeti.SymmetricFunction.of_skew_of_of_apply`: for `f` of degree `n` and `g` of degree `m`,
  `f^⊥ g = 0` when `m < n`, and `f^⊥ g` is its component in degree `m - n`.
* `TauCeti.SymmetricFunction.exists_forall_skew_of_eq_zero`: `f^⊥ g = 0` for every `f` of large
  enough degree.
* `TauCeti.SymmetricFunction.skew_psumOrZero_of_eq_zero_of_lt`,
  `TauCeti.SymmetricFunction.exists_forall_skew_psumOrZero_eq_zero`: `p_r^⊥ f = 0` for `f` of degree
  less than `r`, and every symmetric function is killed by `p_r^⊥` for all large `r`.
* `TauCeti.SymmetricFunction.equivFinsuppOfBasisLeft_comul`,
  `TauCeti.SymmetricFunction.comul_eq_sum_tmul_skew`: for a basis `(bᵢ)` of `Λ_R` and a family
  `(b'ᵢ)` with `⟨bᵢ, b'ⱼ⟩ = δ_(ij)`, the coefficient of `bᵢ ⊗ ·` in `Δ x` is `b'ᵢ^⊥ x`, so
  `Δ x = ∑ᵢ bᵢ ⊗ b'ᵢ^⊥ x`. For the Schur basis, which is its own dual, this is
  `Δ x = ∑_μ s_μ ⊗ s_μ^⊥ x`.
* `TauCeti.SymmetricFunction.comul_of_eq_sum_stableSchur_tmul_skew`: for `g` of degree `n`,
  `Δ g = ∑_μ s_μ ⊗ s_μ^⊥ g` over the partitions `μ` of size at most `n`.
* `TauCeti.SymmetricFunction.comul_skew_apply_eq_rTensor`,
  `TauCeti.SymmetricFunction.comul_skew_apply_eq_lTensor`: `Δ(f^⊥ x) = (f^⊥ ⊗ id)(Δ x)` and
  `Δ(f^⊥ x) = (id ⊗ f^⊥)(Δ x)`.
* `TauCeti.SymmetricFunction.counit_skew_apply`: `ε(f^⊥ x) = ⟨f, x⟩`.
* `TauCeti.SymmetricFunction.skew_apply_mul`: the Leibniz rule `f^⊥(g h) = ∑ (f₁^⊥ g)(f₂^⊥ h)`.
* `TauCeti.SymmetricFunction.skew_apply_mul_of_isPrimitiveElem`,
  `TauCeti.SymmetricFunction.skew_of_stablePsum_apply_mul`: skewing by a primitive element, such as
  a positive power sum `p_n`, is a derivation; `TauCeti.SymmetricFunction.skew_psumOrZero_apply_mul`
  is the case of a power sum `p_r` with `r = 0` allowed, and
  `TauCeti.SymmetricFunction.skew_psumOrZero_apply_one` is `p_r^⊥ 1 = 0`.
* `TauCeti.SymmetricFunction.skew_apply_of_isPrimitiveElem`: `f^⊥ p = ε(f) p + ⟨f, p⟩` for a
  primitive `p`.
* `TauCeti.SymmetricFunction.skew_comp_mulLeft_sub_mulLeft_comp_skew`: for primitive `f` and `p`,
  `f^⊥ ∘ p - p ∘ f^⊥` is multiplication by `⟨f, p⟩`.
* `TauCeti.SymmetricFunction.omega_skew_apply`: `ω (f^⊥ g) = (ω f)^⊥ (ω g)`.
* `TauCeti.SymmetricFunction.skew_comp_mulLeft`: the Leibniz rule as the operator identity
  `f^⊥ ∘ x = ∑ (f₁^⊥ x) ∘ f₂^⊥`.
* `TauCeti.SymmetricFunction.skew_apply_of_stableHsymm`,
  `TauCeti.SymmetricFunction.skew_apply_of_stableEsymm`: `f^⊥ h_n = ∑ ⟨f, h_a⟩ h_b` and
  `f^⊥ e_n = ∑ ⟨f, e_a⟩ e_b`.
* `TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableHsymm`,
  `TauCeti.SymmetricFunction.skew_of_stableEsymm_apply_of_stableEsymm`,
  `TauCeti.SymmetricFunction.skew_of_stableEsymm_apply_of_stableHsymm`,
  `TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableEsymm`: the values of `h_i^⊥` and
  `e_i^⊥` on `h_n` and `e_n`.
* `TauCeti.SymmetricFunction.skew_of_stableHsymm_comp_mulLeft_of_stableHsymm`,
  `TauCeti.SymmetricFunction.skew_of_stableEsymm_comp_mulLeft_of_stableHsymm`: the commutation
  rules `h_m^⊥ ∘ h_n = ∑_(k ≥ 0) h_(n - k) ∘ h_(m - k)^⊥` and
  `e_m^⊥ ∘ h_n = h_n ∘ e_m^⊥ + h_(n - 1) ∘ e_(m - 1)^⊥` for `m ≥ 1`;
  `TauCeti.SymmetricFunction.skew_of_stableEsymm_comp_mulLeft_of_stableEsymm`,
  `TauCeti.SymmetricFunction.skew_of_stableHsymm_comp_mulLeft_of_stableEsymm`: their images under
  `ω`.
* `TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableMsymm`,
  `TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableMsymm_eq_zero`: `h_k^⊥ m_μ` is
  `m_ν` for `ν` the partition `μ` with one part `k` removed, and `0` when `μ` has no part `k`.
* `TauCeti.SymmetricFunction.coeff_specialization_succ`: reading the last variable of a
  specialization through `h_k^⊥`, `x(y₀, …, y_(d-1), t) = ∑_k (h_k^⊥ x)(y₀, …, y_(d-1)) tᵏ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Example 3: the adjoint `f^⊥` of multiplication by `f`.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, Definition 2.8.1: skewing operators.
-/

public section

open DirectSum Finset TensorProduct

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- The endomorphism `g ↦ (⟨f, ·⟩ ⊗ id)(Δ g)`, before it is bundled in `f`. -/
private noncomputable def skewAux (f : SymmetricFunction R) : Module.End R (SymmetricFunction R) :=
  (TensorProduct.lid R _).toLinearMap ∘ₗ (hallInner R f).rTensor _ ∘ₗ Coalgebra.comul

private theorem hallInner_skewAux (f g h : SymmetricFunction R) :
    hallInner R (skewAux f g) h = hallInner R g (f * h) := by
  rw [hallInner_comm g, hallInner_mul, skewAux, LinearMap.comp_apply, LinearMap.comp_apply]
  induction Coalgebra.comul (R := R) g using TensorProduct.inductionOn with
  | tmul u v =>
    simp [LinearMap.BilinForm.tensorDistrib_tmul, hallInner_comm v h, mul_comm]
  | add t t' ht ht' => rw [map_add, map_add, map_add, LinearMap.add_apply, ht, ht', map_add]

/-- Two endomorphisms of `Λ_R` with the same Hall inner products are equal. -/
private theorem ext_hallInner {φ ψ : Module.End R (SymmetricFunction R)}
    (h : ∀ g k, hallInner R (φ g) k = hallInner R (ψ g) k) : φ = ψ :=
  LinearMap.ext fun g => hallInner_injective (LinearMap.ext (h g))

variable (R) in
/-- **The skewing operators**: the algebra homomorphism sending a symmetric function `f` to the
adjoint `f^⊥` of multiplication by `f`, given by `f^⊥ g = (⟨f, ·⟩ ⊗ id)(Δ g)`
(`TauCeti.SymmetricFunction.skew_apply`) and characterized by `⟨f^⊥ g, h⟩ = ⟨g, f h⟩`
(`TauCeti.SymmetricFunction.hallInner_skew`). -/
noncomputable def skew : SymmetricFunction R →ₐ[R] Module.End R (SymmetricFunction R) where
  toFun := skewAux
  map_one' := ext_hallInner fun g k => by simp [hallInner_skewAux]
  map_mul' f f' := ext_hallInner fun g k => by
    simp only [hallInner_skewAux, mul_apply_eq_comp]
    ring_nf
  map_zero' := ext_hallInner fun g k => by simp [hallInner_skewAux]
  map_add' f f' := ext_hallInner fun g k => by simp [hallInner_skewAux, add_mul]
  commutes' r := ext_hallInner fun g k => by
    simp [hallInner_skewAux, Algebra.algebraMap_eq_smul_one]

/-- **The skewing operator of `f` is `g ↦ (⟨f, ·⟩ ⊗ id)(Δ g)`.** -/
theorem skew_apply (f g : SymmetricFunction R) :
    skew R f g = TensorProduct.lid R _ ((hallInner R f).rTensor _ (Coalgebra.comul g)) :=
  (rfl)

/-- **The skewing operator of `f` is the adjoint of multiplication by `f`**:
`⟨f^⊥ g, h⟩ = ⟨g, f h⟩`. -/
@[simp]
theorem hallInner_skew (f g h : SymmetricFunction R) :
    hallInner R (skew R f g) h = hallInner R g (f * h) :=
  hallInner_skewAux f g h

/-- **Adjointness determines the skewing operator**: an endomorphism `φ` of `Λ_R` is `f^⊥` exactly
when `⟨φ g, h⟩ = ⟨g, f h⟩` for all `g` and `h`. -/
theorem eq_skew_iff {f : SymmetricFunction R} {φ : Module.End R (SymmetricFunction R)} :
    φ = skew R f ↔ ∀ g h, hallInner R (φ g) h = hallInner R g (f * h) := by
  refine ⟨fun hφ g h => hφ ▸ hallInner_skew f g h, fun hφ => ext_hallInner fun g k => ?_⟩
  rw [hφ, hallInner_skew]

/-- **The skewing operators commute with each other.** -/
theorem commute_skew (f g : SymmetricFunction R) : Commute (skew R f) (skew R g) :=
  (Commute.all f g).map (skew R)

/-- **Skewing by a function of degree `n` lowers degrees by `n`**: for `f` of degree `n` and `g` of
degree `m`, the component of `f^⊥ g` in degree `k` vanishes unless `k + n = m`. In particular
`f^⊥ g = 0` when `m < n`. -/
theorem skew_of_of_apply_eq_zero {n m k : ℕ} (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) (h : k + n ≠ m) :
    skew R (of _ n f) (of _ m g) k = 0 := by
  refine (stableSchurBasis R k).ext_elem fun μ => ?_
  rw [map_zero, _root_.zero_apply, ← hallInner_of_stableSchur_right, hallInner_skew, of_mul_of,
    hallInner_of_of_of_ne (by omega)]

/-- **Skewing by a function of larger degree gives zero**: for `f` of degree `n` and `g` of degree
`m < n`, `f^⊥ g = 0`. -/
theorem skew_of_of_eq_zero_of_lt {n m : ℕ} (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) (h : m < n) : skew R (of _ n f) (of _ m g) = 0 :=
  DirectSum.ext fun _ => skew_of_of_apply_eq_zero f g (by omega)

/-- **Skewing a homogeneous function by a power sum of larger degree gives zero**: `p_r^⊥ f = 0`
for `f` of degree `n < r`. -/
theorem skew_psumOrZero_of_eq_zero_of_lt {n r : ℕ} (f : stableSymmetricSubmodule R n)
    (h : n < r) : skew R (psumOrZero R r) (of _ n f) = 0 := by
  rw [psumOrZero_of_ne_zero R (Nat.ne_zero_of_lt h), skew_of_of_eq_zero_of_lt _ _ h]

/-- **Skewing a homogeneous function gives its component of degree `m - n`**: for `f` of degree
`n` and `g` of degree `m`, the component of `f^⊥ g` in degree `m - n`, placed back in `Λ_R`, is
`f^⊥ g`. -/
@[simp]
theorem of_skew_of_of_apply {n m : ℕ} (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) :
    of _ (m - n) (skew R (of _ n f) (of _ m g) (m - n)) = skew R (of _ n f) (of _ m g) := by
  by_cases hnm : n ≤ m
  · refine DirectSum.ext fun k => ?_
    by_cases hk : m - n = k
    · subst hk
      rw [of_eq_same]
    · rw [of_eq_of_ne _ _ _ (Ne.symm hk), skew_of_of_apply_eq_zero f g (by omega)]
  · rw [skew_of_of_eq_zero_of_lt f g (by omega), DirectSum.zero_apply, map_zero]

/-- **Skewing by functions of large degree vanishes**: every symmetric function `g` has an `N`,
one past its largest degree, such that `f^⊥ g = 0` for every `f` of degree `n ≥ N`. -/
theorem exists_forall_skew_of_eq_zero (g : SymmetricFunction R) :
    ∃ N, ∀ n, N ≤ n → ∀ f : stableSymmetricSubmodule R n, skew R (of _ n f) g = 0 := by
  induction g using DirectSum.induction_on with
  | zero => exact ⟨0, fun n _ f => map_zero _⟩
  | of m g => exact ⟨m + 1, fun n hn f => skew_of_of_eq_zero_of_lt f g (by omega)⟩
  | add g g' hg hg' =>
    obtain ⟨N, hN⟩ := hg
    obtain ⟨N', hN'⟩ := hg'
    exact ⟨max N N', fun n hn f => by
      rw [map_add, hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn), add_zero]⟩

/-- **Skewing by power sums of large degree vanishes**: every symmetric function `x` has an `N`
such that `p_r^⊥ x = 0` for every `r ≥ N`. -/
theorem exists_forall_skew_psumOrZero_eq_zero (x : SymmetricFunction R) :
    ∃ N, ∀ r, N ≤ r → skew R (psumOrZero R r) x = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_skew_of_eq_zero x
  refine ⟨N, fun r hr => ?_⟩
  obtain rfl | hr0 := eq_or_ne r 0
  · simp
  · rw [psumOrZero_of_ne_zero R hr0, hN r hr]

/-- **Skewing a homogeneous symmetric function, in Schur coordinates**: for `f` of degree `r` and
`g` of degree `m = n + r`, `f^⊥ g = ∑_ν ⟨g, f s_ν⟩ s_ν`, the sum running over the partitions `ν`
of `n`. -/
theorem skew_of_apply_of_eq_sum {n r m : ℕ} (f : stableSymmetricSubmodule R r)
    (g : stableSymmetricSubmodule R m) (h : n + r = m) :
    skew R (of _ r f) (of _ m g) =
      ∑ ν : n.Partition, hallInner R (of _ m g) (of _ r f * of _ n (stableSchur R ν)) •
        of _ n (stableSchur R ν) := by
  refine hallInner_injective ((schurBasis R).ext fun ⟨k, κ⟩ => ?_)
  simp only [schurBasis_apply, hallInner_skew, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  by_cases hk : n = k
  · subst hk
    simp [Finsupp.single_apply]
  · simp [of_mul_of, hallInner_of_of_of_ne hk, hallInner_of_of_of_ne (by omega : m ≠ r + k)]

section DualBasis

variable {ι : Type*} [DecidableEq ι] {b : Module.Basis ι R (SymmetricFunction R)}
  {b' : ι → SymmetricFunction R}

/-- **The coordinates of the coproduct in a basis of the first factor**: if `(b'ᵢ)` is dual to the
basis `(bᵢ)`, that is `⟨bᵢ, b'ⱼ⟩ = δ_(ij)`, then the coefficient of `bᵢ ⊗ ·` in `Δ x` is
`b'ᵢ^⊥ x`. -/
theorem equivFinsuppOfBasisLeft_comul
    (hb : ∀ i j, hallInner R (b i) (b' j) = if i = j then 1 else 0) (x : SymmetricFunction R)
    (i : ι) :
    equivFinsuppOfBasisLeft b (Coalgebra.comul x) i = skew R (b' i) x := by
  have hcoord : b.coord i = hallInner R (b' i) := LinearMap.ext fun y => by
    rw [Module.Basis.coord_apply, b.repr_apply_eq_apply_of_dual hb, hallInner_comm]
  rw [equivFinsuppOfBasisLeft_apply, hcoord, ← skew_apply]

/-- **The coproduct in a pair of dual families**: if `(b'ᵢ)` is dual to the basis `(bᵢ)`, that is
`⟨bᵢ, b'ⱼ⟩ = δ_(ij)`, then `Δ x = ∑ᵢ bᵢ ⊗ b'ᵢ^⊥ x`, the sum running over any finite set `S` of
indices outside of which `b'ᵢ^⊥ x` vanishes. For the Schur basis, dual to itself
(`TauCeti.SymmetricFunction.hallInner_schurBasis`), and `x = s_λ` this is the coproduct formula
`Δ s_λ = ∑_μ s_μ ⊗ s_(λ/μ)` of Macdonald, Chapter I, Section 5. -/
theorem comul_eq_sum_tmul_skew
    (hb : ∀ i j, hallInner R (b i) (b' j) = if i = j then 1 else 0) (x : SymmetricFunction R)
    {S : Finset ι} (hS : ∀ i ∉ S, skew R (b' i) x = 0) :
    Coalgebra.comul x = ∑ i ∈ S, b i ⊗ₜ[R] skew R (b' i) x := by
  have hsupp : (equivFinsuppOfBasisLeft b (Coalgebra.comul x)).support ⊆ S :=
    fun i hi => by_contra fun h => Finsupp.mem_support_iff.1 hi <| by
      rw [equivFinsuppOfBasisLeft_comul hb, hS i h]
  rw [← (equivFinsuppOfBasisLeft b).symm_apply_apply (Coalgebra.comul x),
    equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_of_support_subset _ hsupp _
      fun _ _ => tmul_zero _ _]
  simp only [equivFinsuppOfBasisLeft_comul hb]

end DualBasis

/-- **The coproduct of a homogeneous symmetric function in the Schur functions**: for `g` of degree
`n`, `Δ g = ∑_(|μ| ≤ n) s_μ ⊗ s_μ^⊥ g`, the sum running over the partitions `μ` of size at most
`n`. -/
theorem comul_of_eq_sum_stableSchur_tmul_skew {n : ℕ} (g : stableSymmetricSubmodule R n) :
    Coalgebra.comul (R := R) (of _ n g : SymmetricFunction R) =
      ∑ k ∈ Finset.range (n + 1), ∑ μ : k.Partition,
        of _ k (stableSchur R μ) ⊗ₜ[R] skew R (of _ k (stableSchur R μ)) (of _ n g) := by
  rw [comul_eq_sum_tmul_skew hallInner_schurBasis _
    (S := (Finset.range (n + 1)).sigma fun _ => Finset.univ) fun μ hμ => ?_, Finset.sum_sigma]
  · simp only [schurBasis_apply]
  · rw [schurBasis_apply, skew_of_of_eq_zero_of_lt _ g (by simpa using hμ)]

/-- The skewing operator `f^⊥` is the matrix coefficient map of `⟨f, ·⟩` for the regular comodule
`Λ_R` over itself, whose coaction is `Δ`. -/
private theorem skew_eq_matrixCoefficientLinear (f : SymmetricFunction R) :
    skew R f = Comodule.matrixCoefficientLinear (C := SymmetricFunction R) (hallInner R f) :=
  LinearMap.ext fun g => by
    rw [skew_apply, Comodule.matrixCoefficientLinear_apply, Comodule.matrixCoefficient_def,
      Comodule.instSelf_coact, LinearMap.rTensor_def]

/-- **Skewing commutes with the coproduct, in the first factor**: `Δ(f^⊥ x) = (f^⊥ ⊗ id)(Δ x)`.
This is coassociativity, in the form of the comultiplication formula
`TauCeti.Comodule.comul_matrixCoefficient` for matrix coefficients of the regular comodule. -/
theorem comul_skew_apply_eq_rTensor (f x : SymmetricFunction R) :
    Coalgebra.comul (R := R) (skew R f x) = (skew R f).rTensor _ (Coalgebra.comul x) := by
  rw [skew_eq_matrixCoefficientLinear, Comodule.matrixCoefficientLinear_apply,
    Comodule.comul_matrixCoefficient, Comodule.instSelf_coact, LinearMap.rTensor_def]

/-- **Skewing commutes with the coproduct, in the second factor**: `Δ(f^⊥ x) = (id ⊗ f^⊥)(Δ x)`,
which follows from `TauCeti.SymmetricFunction.comul_skew_apply_eq_rTensor` since `Δ` is
cocommutative. -/
theorem comul_skew_apply_eq_lTensor (f x : SymmetricFunction R) :
    Coalgebra.comul (R := R) (skew R f x) = (skew R f).lTensor _ (Coalgebra.comul x) := by
  rw [← Coalgebra.comm_comul R (skew R f x), comul_skew_apply_eq_rTensor, ← LinearMap.lTensor_comm,
    Coalgebra.comm_comul]

/-- **The counit of a skewed symmetric function**: `ε(f^⊥ x) = ⟨f, x⟩`, the counit formula
`TauCeti.Comodule.counit_matrixCoefficient` for matrix coefficients of the regular comodule. -/
@[simp]
theorem counit_skew_apply (f x : SymmetricFunction R) :
    Coalgebra.counit (R := R) (skew R f x) = hallInner R f x := by
  rw [skew_eq_matrixCoefficientLinear, Comodule.matrixCoefficientLinear_apply,
    Comodule.counit_matrixCoefficient]

/-- Pairing with `g ⊗ h` turns multiplication by `a ⊗ b` into skewing by `a` and `b`:
`⟨g ⊗ h, (a ⊗ b) t⟩ = ⟨a^⊥ g ⊗ b^⊥ h, t⟩`. -/
private theorem tmul_hallInner_tmul_mul (a b g h : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (g ⊗ₜ h) ((a ⊗ₜ b) * t) =
      (hallInner R).tmul (hallInner R) (skew R a g ⊗ₜ skew R b h) t := by
  induction t using TensorProduct.inductionOn with
  | tmul c d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.BilinForm.tensorDistrib_tmul,
      LinearMap.BilinForm.tensorDistrib_tmul, hallInner_skew, hallInner_skew]
  | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht']

/-- **The Leibniz rule for skewing operators**: `f^⊥(g h) = ∑ (f₁^⊥ g)(f₂^⊥ h)` for any
representation `Δ f = ∑ f₁ ⊗ f₂` of the coproduct of `f`. -/
theorem skew_apply_mul {ι : Type*} {f : SymmetricFunction R} (𝓡 : Coalgebra.Repr R f ι)
    (g h : SymmetricFunction R) :
    skew R f (g * h) = ∑ i ∈ 𝓡.index, skew R (𝓡.left i) g * skew R (𝓡.right i) h := by
  refine hallInner_injective (LinearMap.ext fun k => ?_)
  rw [hallInner_skew, hallInner_mul, Bialgebra.comul_mul, ← 𝓡.eq, Finset.sum_mul, map_sum,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tmul_hallInner_tmul_mul, ← hallInner_mul]

/-- **Skewing by a primitive element is a derivation**: if `f` is primitive, that is
`ε(f) = 0` and `Δ f = 1 ⊗ f + f ⊗ 1`, then `f^⊥(g h) = (f^⊥ g) h + g (f^⊥ h)`. -/
theorem skew_apply_mul_of_isPrimitiveElem {f : SymmetricFunction R}
    (hf : Bialgebra.IsPrimitiveElem R f) (g h : SymmetricFunction R) :
    skew R f (g * h) = skew R f g * h + g * skew R f h := by
  let 𝓡 : Coalgebra.Repr R f (Fin 2) :=
    { index := Finset.univ
      left := ![1, f]
      right := ![f, 1]
      eq := by simp [Fin.sum_univ_two, hf.comul_eq_tmul_add_tmul] }
  rw [skew_apply_mul 𝓡, Fin.sum_univ_two, add_comm]
  simp [𝓡]

/-- **Skewing by a positive power sum is a derivation**: `p_n^⊥(g h) = (p_n^⊥ g) h + g (p_n^⊥ h)`
for `n ≠ 0`. -/
theorem skew_of_stablePsum_apply_mul {n : ℕ} (hn : n ≠ 0) (g h : SymmetricFunction R) :
    skew R (of _ n (stablePsum R hn)) (g * h) =
      skew R (of _ n (stablePsum R hn)) g * h + g * skew R (of _ n (stablePsum R hn)) h :=
  skew_apply_mul_of_isPrimitiveElem (isPrimitiveElem_of_stablePsum R hn) g h

/-- **Skewing by a power sum is a derivation**: `p_r^⊥ (x y) = (p_r^⊥ x) y + x (p_r^⊥ y)`. This is
`TauCeti.SymmetricFunction.skew_of_stablePsum_apply_mul` with `r = 0` allowed. -/
theorem skew_psumOrZero_apply_mul (r : ℕ) (x y : SymmetricFunction R) :
    skew R (psumOrZero R r) (x * y) =
      skew R (psumOrZero R r) x * y + x * skew R (psumOrZero R r) y := by
  obtain rfl | hr := eq_or_ne r 0
  · simp
  · rw [psumOrZero_of_ne_zero R hr, skew_of_stablePsum_apply_mul]

/-- **Skewing by a power sum kills the constants**: `p_r^⊥ 1 = 0`. -/
@[simp]
theorem skew_psumOrZero_apply_one (r : ℕ) : skew R (psumOrZero R r) 1 = 0 := by
  simpa using skew_psumOrZero_apply_mul r (1 : SymmetricFunction R) 1

/-- **Skewing a primitive element**: if `p` is primitive, then `f^⊥ p = ε(f) p + ⟨f, p⟩`, since
`⟨p, f k⟩ = ⟨f ⊗ k, 1 ⊗ p + p ⊗ 1⟩ = ε(f) ⟨k, p⟩ + ⟨f, p⟩ ε(k)`. -/
theorem skew_apply_of_isPrimitiveElem (f : SymmetricFunction R) {p : SymmetricFunction R}
    (hp : Bialgebra.IsPrimitiveElem R p) :
    skew R f p = Coalgebra.counit (R := R) f • p + hallInner R f p • 1 := by
  refine hallInner_injective (LinearMap.ext fun k => ?_)
  rw [hallInner_skew, hallInner_comm, hallInner_mul, hp.comul_eq_tmul_add_tmul]
  simp only [map_add, LinearMap.BilinForm.tensorDistrib_tmul, hallInner_one_left,
    hallInner_one_right, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hallInner_comm k p]
  ring

/-- **The commutator of skewing and multiplication by primitive elements**: for primitive `f` and
`p`, `f^⊥ ∘ p - p ∘ f^⊥` is multiplication by the scalar `⟨f, p⟩`, where `p` stands for
multiplication by `p`. -/
theorem skew_comp_mulLeft_sub_mulLeft_comp_skew {f p : SymmetricFunction R}
    (hf : Bialgebra.IsPrimitiveElem R f) (hp : Bialgebra.IsPrimitiveElem R p) :
    skew R f ∘ₗ LinearMap.mulLeft R p - LinearMap.mulLeft R p ∘ₗ skew R f =
      hallInner R f p • LinearMap.id := by
  ext g
  simp [skew_apply_mul_of_isPrimitiveElem hf, skew_apply_of_isPrimitiveElem f hp,
    hf.counit_eq_zero]

/-- **`ω` conjugates skewing operators**: `ω (f^⊥ g) = (ω f)^⊥ (ω g)` for all symmetric functions
`f` and `g`. -/
theorem omega_skew_apply (f g : SymmetricFunction R) :
    omega R (skew R f g) = skew R (omega R f) (omega R g) := by
  refine hallInner_injective (LinearMap.ext fun h => ?_)
  calc hallInner R (omega R (skew R f g)) h
      = hallInner R g (f * omega R h) := by
        rw [← hallInner_omega_omega, omega_omega, hallInner_skew]
    _ = hallInner R (skew R (omega R f) (omega R g)) h := by
        rw [hallInner_skew, ← hallInner_omega_omega, map_mul, omega_omega]

/-- **The Leibniz rule as an operator identity**: `f^⊥ ∘ x = ∑ (f₁^⊥ x) ∘ f₂^⊥` for any
representation `Δ f = ∑ f₁ ⊗ f₂` of the coproduct of `f`, where `x` and `f₁^⊥ x` stand for
multiplication by them. -/
theorem skew_comp_mulLeft {ι : Type*} {f : SymmetricFunction R} (𝓡 : Coalgebra.Repr R f ι)
    (x : SymmetricFunction R) :
    skew R f ∘ₗ LinearMap.mulLeft R x =
      ∑ i ∈ 𝓡.index, LinearMap.mulLeft R (skew R (𝓡.left i) x) ∘ₗ skew R (𝓡.right i) := by
  ext g
  simp [skew_apply_mul 𝓡]

/-! ### Skewing by complete homogeneous and elementary symmetric functions -/

/-- **Skewing a complete homogeneous symmetric function**: `f^⊥ h_n = ∑_(a + b = n) ⟨f, h_a⟩ h_b`,
since `Δ(h_n) = ∑_(a + b = n) h_a ⊗ h_b`. -/
theorem skew_apply_of_stableHsymm (f : SymmetricFunction R) (n : ℕ) :
    skew R f (of _ n (stableHsymm R n)) = ∑ p ∈ antidiagonal n,
      hallInner R f (of _ p.1 (stableHsymm R p.1)) • of _ p.2 (stableHsymm R p.2) := by
  simp [skew_apply]

/-- **Skewing an elementary symmetric function**: `f^⊥ e_n = ∑_(a + b = n) ⟨f, e_a⟩ e_b`, since
`Δ(e_n) = ∑_(a + b = n) e_a ⊗ e_b`. -/
theorem skew_apply_of_stableEsymm (f : SymmetricFunction R) (n : ℕ) :
    skew R f (of _ n (stableEsymm R n)) = ∑ p ∈ antidiagonal n,
      hallInner R f (of _ p.1 (stableEsymm R p.1)) • of _ p.2 (stableEsymm R p.2) := by
  simp [skew_apply]

/-- **`h_i^⊥ h_n = h_(n - i)`**, with `h_k = 0` for `k < 0`. -/
@[simp]
theorem skew_of_stableHsymm_apply_of_stableHsymm (i n : ℕ) :
    skew R (of _ i (stableHsymm R i)) (of _ n (stableHsymm R n)) = hsymmInt R (n - i) := by
  simp [skew_apply_of_stableHsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    hsymmInt_natCast_sub, ite_smul]

/-- **`e_i^⊥ e_n = e_(n - i)`**, with `e_k = 0` for `k < 0`. -/
@[simp]
theorem skew_of_stableEsymm_apply_of_stableEsymm (i n : ℕ) :
    skew R (of _ i (stableEsymm R i)) (of _ n (stableEsymm R n)) = esymmInt R (n - i) := by
  simp [skew_apply_of_stableEsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    esymmInt_natCast_sub, ite_smul]

/-- **`e_i^⊥ h_n` is `h_(n - i)` for `i ≤ 1`, and `0` for `i ≥ 2`**, with `h_k = 0` for `k < 0`. -/
@[simp]
theorem skew_of_stableEsymm_apply_of_stableHsymm (i n : ℕ) :
    skew R (of _ i (stableEsymm R i)) (of _ n (stableHsymm R n)) =
      if i ≤ 1 then hsymmInt R (n - i) else 0 := by
  split_ifs with hi <;>
    simp [skew_apply_of_stableHsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      hsymmInt_natCast_sub, ite_smul, hi]

/-- **`e_i^⊥ h_k` is `h_(k - i)` for `i ≤ 1`, and `0` for `i ≥ 2`**, for an integer `k`, with
`h_k = 0` for `k < 0`. -/
@[simp]
theorem skew_of_stableEsymm_apply_hsymmInt (i : ℕ) (k : ℤ) :
    skew R (of _ i (stableEsymm R i)) (hsymmInt R k) =
      if i ≤ 1 then hsymmInt R (k - i) else 0 := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [hsymmInt_of_neg hk, hsymmInt_of_neg (show k - i < 0 by omega)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [hsymmInt_natCast, skew_of_stableEsymm_apply_of_stableHsymm]

/-- **`h_i^⊥ e_n` is `e_(n - i)` for `i ≤ 1`, and `0` for `i ≥ 2`**, with `e_k = 0` for `k < 0`. -/
@[simp]
theorem skew_of_stableHsymm_apply_of_stableEsymm (i n : ℕ) :
    skew R (of _ i (stableHsymm R i)) (of _ n (stableEsymm R n)) =
      if i ≤ 1 then esymmInt R (n - i) else 0 := by
  split_ifs with hi <;>
    simp [skew_apply_of_stableEsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      esymmInt_natCast_sub, ite_smul, hi]

/-- The Leibniz rule for `h_m^⊥`: `h_m^⊥ ∘ x = ∑_(a + b = m) (h_a^⊥ x) ∘ h_b^⊥`. -/
private theorem skew_of_stableHsymm_comp_mulLeft (m : ℕ) (x : SymmetricFunction R) :
    skew R (of _ m (stableHsymm R m)) ∘ₗ LinearMap.mulLeft R x =
      ∑ p ∈ antidiagonal m, LinearMap.mulLeft R (skew R (of _ p.1 (stableHsymm R p.1)) x) ∘ₗ
        skew R (of _ p.2 (stableHsymm R p.2)) :=
  skew_comp_mulLeft ⟨_, _, _, (comul_of_stableHsymm R m).symm⟩ x

/-- The Leibniz rule for `e_m^⊥`: `e_m^⊥ ∘ x = ∑_(a + b = m) (e_a^⊥ x) ∘ e_b^⊥`. -/
private theorem skew_of_stableEsymm_comp_mulLeft (m : ℕ) (x : SymmetricFunction R) :
    skew R (of _ m (stableEsymm R m)) ∘ₗ LinearMap.mulLeft R x =
      ∑ p ∈ antidiagonal m, LinearMap.mulLeft R (skew R (of _ p.1 (stableEsymm R p.1)) x) ∘ₗ
        skew R (of _ p.2 (stableEsymm R p.2)) :=
  skew_comp_mulLeft ⟨_, _, _, (comul_of_stableEsymm R m).symm⟩ x

/-- **The commutation rule of `h_m^⊥` with multiplication by `h_n`**:
`h_m^⊥ ∘ h_n = ∑_(k ≥ 0) h_(n - k) ∘ h_(m - k)^⊥`, with `h_j = 0` for `j < 0`, where `h_j` on the
left of a composition stands for multiplication by `h_j`. -/
theorem skew_of_stableHsymm_comp_mulLeft_of_stableHsymm (m n : ℕ) :
    skew R (of _ m (stableHsymm R m)) ∘ₗ LinearMap.mulLeft R (of _ n (stableHsymm R n)) =
      ∑ k ∈ range (m + 1),
        LinearMap.mulLeft R (hsymmInt R (n - k)) ∘ₗ
          skew R (of _ (m - k) (stableHsymm R (m - k))) := by
  rw [skew_of_stableHsymm_comp_mulLeft, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

/-- **The commutation rule of `e_m^⊥` with multiplication by `e_n`**, the image of
`TauCeti.SymmetricFunction.skew_of_stableHsymm_comp_mulLeft_of_stableHsymm` under `ω`:
`e_m^⊥ ∘ e_n = ∑_(k ≥ 0) e_(n - k) ∘ e_(m - k)^⊥`, with `e_j = 0` for `j < 0`. -/
theorem skew_of_stableEsymm_comp_mulLeft_of_stableEsymm (m n : ℕ) :
    skew R (of _ m (stableEsymm R m)) ∘ₗ LinearMap.mulLeft R (of _ n (stableEsymm R n)) =
      ∑ k ∈ range (m + 1),
        LinearMap.mulLeft R (esymmInt R (n - k)) ∘ₗ
          skew R (of _ (m - k) (stableEsymm R (m - k))) := by
  rw [skew_of_stableEsymm_comp_mulLeft, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

/-- **The commutation rule of `e_m^⊥` with multiplication by `h_n`**: for `m ≥ 1`,
`e_m^⊥ ∘ h_n = h_n ∘ e_m^⊥ + h_(n - 1) ∘ e_(m - 1)^⊥`, with `h_(-1) = 0`, where `h_j` on the left
of a composition stands for multiplication by `h_j`. -/
theorem skew_of_stableEsymm_comp_mulLeft_of_stableHsymm {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    skew R (of _ m (stableEsymm R m)) ∘ₗ LinearMap.mulLeft R (of _ n (stableHsymm R n)) =
      LinearMap.mulLeft R (of _ n (stableHsymm R n)) ∘ₗ skew R (of _ m (stableEsymm R m)) +
        LinearMap.mulLeft R (hsymmInt R (n - 1)) ∘ₗ
          skew R (of _ (m - 1) (stableEsymm R (m - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  rw [skew_of_stableEsymm_comp_mulLeft, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ', Finset.sum_range_succ']
  -- only the terms `k = 0` and `k = 1` survive
  rw [Finset.sum_eq_zero fun i _ => ?_, zero_add, add_comm] <;>
    simp [skew_of_stableEsymm_apply_of_stableHsymm]

/-- **The commutation rule of `h_m^⊥` with multiplication by `e_n`**, the image of
`TauCeti.SymmetricFunction.skew_of_stableEsymm_comp_mulLeft_of_stableHsymm` under `ω`: for
`m ≥ 1`, `h_m^⊥ ∘ e_n = e_n ∘ h_m^⊥ + e_(n - 1) ∘ h_(m - 1)^⊥`, with `e_(-1) = 0`. -/
theorem skew_of_stableHsymm_comp_mulLeft_of_stableEsymm {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    skew R (of _ m (stableHsymm R m)) ∘ₗ LinearMap.mulLeft R (of _ n (stableEsymm R n)) =
      LinearMap.mulLeft R (of _ n (stableEsymm R n)) ∘ₗ skew R (of _ m (stableHsymm R m)) +
        LinearMap.mulLeft R (esymmInt R (n - 1)) ∘ₗ
          skew R (of _ (m - 1) (stableHsymm R (m - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  rw [skew_of_stableHsymm_comp_mulLeft, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ', Finset.sum_range_succ']
  -- only the terms `k = 0` and `k = 1` survive
  rw [Finset.sum_eq_zero fun i _ => ?_, zero_add, add_comm] <;>
    simp [skew_of_stableHsymm_apply_of_stableEsymm]

/-! ### Skewing the monomial symmetric functions -/

/-- Pairing `h_k^⊥ m_μ` with `h_ρ` gives `⟨m_μ, h_k h_ρ⟩`, which is `1` exactly when the parts of
`μ` are those of `ρ` together with one part `k`. -/
private theorem hallInner_skew_of_stableHsymm_of_stableMsymm_hsymmPartBasis {n k : ℕ} (hk : k ≠ 0)
    (μ : n.Partition) (ρ : Σ d : ℕ, d.Partition) :
    hallInner R (skew R (of _ k (stableHsymm R k)) (of _ n (stableMsymm R μ)))
        (hsymmPartBasis R ρ) = if μ.parts = k ::ₘ ρ.2.parts then 1 else 0 := by
  rw [hallInner_skew, hsymmPartBasis_apply, of_stableHsymmPart, ← Multiset.prod_cons,
    ← Multiset.map_cons fun i => (of _ i (stableHsymm R i) : SymmetricFunction R)]
  exact hallInner_of_stableMsymm_prod_map_of_stableHsymm μ
    (Multiset.forall_mem_cons.mpr ⟨Nat.pos_of_ne_zero hk, fun _ => ρ.2.parts_pos⟩)

/-- **Skewing `m_μ` by `h_k` removes a part `k`**: if the parts of `μ` are those of `ν` together
with one part `k`, then `h_k^⊥ m_μ = m_ν`. -/
theorem skew_of_stableHsymm_apply_of_stableMsymm {n m k : ℕ} {μ : n.Partition} {ν : m.Partition}
    (h : μ.parts = k ::ₘ ν.parts) :
    skew R (of _ k (stableHsymm R k)) (of _ n (stableMsymm R μ)) = of _ m (stableMsymm R ν) := by
  have hk : k ≠ 0 := (μ.parts_pos (h ▸ Multiset.mem_cons_self k ν.parts)).ne'
  refine hallInner_injective ((hsymmPartBasis R).ext fun ρ => ?_)
  rw [hallInner_skew_of_stableHsymm_of_stableMsymm_hsymmPartBasis hk, hsymmPartBasis_apply,
    of_stableHsymmPart, hallInner_of_stableMsymm_prod_map_of_stableHsymm ν fun _ => ρ.2.parts_pos]
  simp only [h, Multiset.cons_inj_right]

/-- **Skewing `m_μ` by `h_k` vanishes when `μ` has no part `k`**, for `k ≥ 1`. -/
theorem skew_of_stableHsymm_apply_of_stableMsymm_eq_zero {n k : ℕ} (hk : k ≠ 0) {μ : n.Partition}
    (h : k ∉ μ.parts) : skew R (of _ k (stableHsymm R k)) (of _ n (stableMsymm R μ)) = 0 := by
  refine hallInner_injective ((hsymmPartBasis R).ext fun ρ => ?_)
  rw [hallInner_skew_of_stableHsymm_of_stableMsymm_hsymmPartBasis hk, map_zero,
    LinearMap.zero_apply]
  exact ite_eq_right fun he => h (by rw [he]; exact Multiset.mem_cons_self k _)

/-! ### Coefficients through skewing operators -/

/-- **Reading off the last variable through `h_k^⊥`**: the coefficient of `x^a` in the
specialization of `x` to `d + 1` variables is the coefficient of `x^a` with the last exponent `k`
dropped in the specialization of `h_k^⊥ x` to `d` variables. Equivalently,
`x(y₀, …, y_(d-1), t) = ∑_k (h_k^⊥ x)(y₀, …, y_(d-1)) tᵏ`. -/
theorem coeff_specialization_succ {d : ℕ} (x : SymmetricFunction R) (a : Fin (d + 1) →₀ ℕ) :
    (specialization R (d + 1) x).coeff a =
      (specialization R d
        (skew R (of _ (a (Fin.last d)) (stableHsymm R (a (Fin.last d)))) x)).coeff
          (Finsupp.equivFunOnFinite.symm fun i => a i.castSucc) := by
  rw [← hallInner_prod_of_stableHsymm, ← hallInner_prod_of_stableHsymm, Fin.prod_univ_castSucc,
    hallInner_comm, hallInner_comm _ (skew R _ x), hallInner_skew, mul_comm]
  refine congrArg (fun p => hallInner R x (_ * p)) (Finset.prod_congr rfl fun i _ => ?_)
  rw [Finsupp.coe_equivFunOnFinite_symm]

end TauCeti.SymmetricFunction
