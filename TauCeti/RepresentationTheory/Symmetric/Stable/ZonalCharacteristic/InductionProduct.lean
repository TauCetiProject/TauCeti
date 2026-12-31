/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.ZonalCharacteristic
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Data.Nat.Factorial.NatCast

/-!
# The induction product of bi-invariant functions of perfect matchings

Let `D` be a perfect matching of a set `α` with `2 m` points and `E` one of a set `β` with `2 n`
points, with centralizers `K` and `K'` in the permutation groups of `α` and of `β`. The matching
`D ⊕ E` of `α ⊕ β` pairs points within the two summands, and its centralizer `L` contains the block
subgroup `K × K'`. For functions `f` on the permutations of `α` and `g` on those of `β`, the
**induction product** `f ∘ g` is the `L`-bi-invariant function on the permutations of `α ⊕ β`
obtained by averaging the external product `f × g` over `L` on both sides,

`(f ∘ g)(x) = |L|⁻² ∑_{l, l' ∈ L} (f × g)(l x l')`,

where `(f × g)(σ ⊕ τ) = f(σ) g(τ)` on the block permutations and `f × g` vanishes elsewhere. In
the notation of the group algebra this is `e_L (f × g) e_L` for the idempotent
`e_L = |L|⁻¹ ∑_{l ∈ L} l`.

The induction product combines bi-invariant functions for `2 m` and for `2 n` points into one for
`2 (m + n)` points. It is not the convolution of bi-invariant functions for a fixed number of
points, which preserves the number of points.

The coset type of a block permutation `σ ⊕ τ` relative to `D ⊕ E` is the union of the coset types of
`σ` and of `τ` (`TauCeti.PerfectMatching.parts_cosetType_sumCongr`), and the coset type is
bi-invariant. Hence the unnormalized characteristic `ch'(f) = ∑_g f(g) p_(type g)` is multiplicative
for the induction product: `ch'(f ∘ g) = ch'(f) ch'(g)`. Since `|L| = 2 ^ (m + n) (m + n)!`, the
normalized zonal characteristic `|K|⁻¹ ch'` is multiplicative up to the factor
`|K| |K'| / |L| = 1 / binom(m + n, m)`.

## Main definitions

* `TauCeti.PerfectMatching.inductionProduct`: the induction product `f ∘ g`, a bilinear map from
  the bi-`K`-invariant and the bi-`K'`-invariant functions to the bi-`L`-invariant functions.

## Main results

* `TauCeti.PerfectMatching.inductionProduct_apply`: the defining formula of `f ∘ g`.
* `TauCeti.PerfectMatching.cosetTypeCharacteristic_inductionProduct`,
  `TauCeti.PerfectMatching.of_cosetTypeCharacteristic_inductionProduct`:
  **the characteristic is multiplicative**, `ch'(f ∘ g) = ch'(f) ch'(g)`.
* `TauCeti.PerfectMatching.zonalCharacteristic_inductionProduct`: the zonal characteristic of
  `f ∘ g` is `binom(m + n, m)⁻¹` times the product of the zonal characteristics of `f` and `g`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VII.2,
  pp. 403–405, for the characteristic `ch'` of the pair `(S_{2 n}, H_n)`, and Chapter I.7,
  (7.3)–(7.4), for the induction product of class functions of the symmetric groups, which the
  product here parallels.
-/

public section

open Equiv Subgroup
open scoped Nat

namespace TauCeti.PerfectMatching

open SymmetricFunction

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {m n : ℕ}
  (D : PerfectMatching α) (E : PerfectMatching β)

/-! ### The characteristic of an external product -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The external product `f × g` of functions on the permutations of `α` and of `β`: the function on
the permutations of `α ⊕ β` with value `f(σ) g(τ)` at the block permutation `σ ⊕ τ`, vanishing off
the block permutations. -/
private noncomputable def externalProduct (f : Perm α → R) (g : Perm β → R) :
    Perm (α ⊕ β) → R :=
  ∑ a, ∑ b, (Pi.single (Perm.sumCongr a b) (f a * g b) : Perm (α ⊕ β) → R)

/-- The characteristic `ch'` relative to `D ⊕ E` of the external product `f × g` is the product of
the characteristics of `f` and `g`. -/
private theorem cosetTypeCharacteristic_externalProduct (hα : Fintype.card α = 2 * m)
    (hβ : Fintype.card β = 2 * n) (f : Perm α → R) (g : Perm β → R) :
    (D.sumCongr E).cosetTypeCharacteristic (n := m + n) (by rw [Fintype.card_sum, hα, hβ, mul_add])
        R (externalProduct f g) =
      stableSymmetricMul R m n (D.cosetTypeCharacteristic hα R f)
        (E.cosetTypeCharacteristic hβ R g) := by
  simp only [externalProduct, map_sum, cosetTypeCharacteristic_single]
  simp only [cosetTypeCharacteristic_apply, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [stableSymmetricMul_stablePsumPart R (D.parts_cosetType_sumCongr hα E hβ a b), mul_comm]

/-- Translating a function on both sides by elements of the centralizer `L` of `D` does not change
its characteristic `ch'`, since the coset type is `L`-bi-invariant. -/
private theorem sum_smul_stablePsumPart_cosetType_mul_mul {n : ℕ} (hα : Fintype.card α = 2 * n)
    (F : Perm α → R) (l l' : centralizer {D.val}) :
    ∑ x, F (l * x * l') • stablePsumPart R (D.cosetType hα x) =
      ∑ x, F x • stablePsumPart R (D.cosetType hα x) :=
  Fintype.sum_equiv ((Equiv.mulRight (l' : Perm α)).trans (Equiv.mulLeft (l : Perm α))) _ _
    fun x ↦ by
      simp [mul_assoc, ← Subgroup.biInvariant_iff.1 (D.biInvariant_cosetType hα) l l' x]

end CommSemiring

/-! ### The induction product -/

section Field

variable (k : Type*) [Field k] [Fintype (centralizer {(D.sumCongr E).val})]

/-- The function underlying the induction product: the average over `L × L` of the translates
`x ↦ (f × g)(l x l')` of the external product. -/
private noncomputable def inductionProductFun (f : Perm α → k) (g : Perm β → k) :
    Perm (α ⊕ β) → k := fun x ↦
  ((Fintype.card (centralizer {(D.sumCongr E).val}) : k) ^ 2)⁻¹ *
    ∑ l : centralizer {(D.sumCongr E).val}, ∑ l' : centralizer {(D.sumCongr E).val},
      externalProduct f g (l * x * l')

/-- The average over `L × L` of the translates of a function is `L`-bi-invariant. -/
private theorem biInvariant_inductionProductFun (f : Perm α → k) (g : Perm β → k) :
    (centralizer {(D.sumCongr E).val}).BiInvariant (inductionProductFun D E k f g) := by
  refine Subgroup.biInvariant_iff.2 fun a b x ↦ ?_
  simp only [inductionProductFun]
  congr 1
  -- Translating by `a` and `b` reindexes the two sums over the centralizer.
  exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun l ↦
    Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun l' ↦ by simp [mul_assoc]

/-- Each of the `|L| ^ 2` translates of the external product has the same characteristic `ch'`, so
averaging over them does not change it. -/
private theorem cosetTypeCharacteristic_inductionProductFun [CharZero k] {N : ℕ}
    (hαβ : Fintype.card (α ⊕ β) = 2 * N) (f : Perm α → k) (g : Perm β → k) :
    (D.sumCongr E).cosetTypeCharacteristic hαβ k (inductionProductFun D E k f g) =
      (D.sumCongr E).cosetTypeCharacteristic hαβ k (externalProduct f g) := by
  have hL : (Fintype.card (centralizer {(D.sumCongr E).val}) : k) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc (D.sumCongr E).cosetTypeCharacteristic hαβ k (inductionProductFun D E k f g)
      = ((Fintype.card (centralizer {(D.sumCongr E).val}) : k) ^ 2)⁻¹ •
          ∑ l : centralizer {(D.sumCongr E).val}, ∑ l' : centralizer {(D.sumCongr E).val},
            ∑ x, externalProduct f g (l * x * l') •
              stablePsumPart k ((D.sumCongr E).cosetType hαβ x) := by
        simp only [cosetTypeCharacteristic_apply, inductionProductFun, mul_smul, Finset.sum_smul,
          ← Finset.smul_sum]
        rw [Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    _ = (D.sumCongr E).cosetTypeCharacteristic hαβ k (externalProduct f g) := by
        simp only [sum_smul_stablePsumPart_cosetType_mul_mul, ← cosetTypeCharacteristic_apply,
          Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, ← sq,
          inv_mul_cancel₀ (pow_ne_zero 2 hL), one_smul]

/-- **The induction product** of bi-invariant functions of perfect matchings: for a function `f`
on the permutations of `α` that is bi-invariant under the centralizer `K` of `D`, and a function `g`
on the permutations of `β` that is bi-invariant under the centralizer `K'` of `E`, the function

`(f ∘ g)(x) = |L|⁻² ∑_{l, l' ∈ L} (f × g)(l x l')`

on the permutations of `α ⊕ β`, where `L` is the centralizer of `D ⊕ E` and the external product
`f × g` takes the value `f(σ) g(τ)` at the block permutation `σ ⊕ τ` and vanishes off the block
permutations (`TauCeti.PerfectMatching.inductionProduct_apply`). It is bi-invariant under `L`, and
the characteristic `ch'` takes it to the product of symmetric functions
(`TauCeti.PerfectMatching.cosetTypeCharacteristic_inductionProduct`). -/
noncomputable def inductionProduct :
    (centralizer {D.val}).HeckeFunctionAlgebra k →ₗ[k] (centralizer {E.val}).HeckeFunctionAlgebra k
      →ₗ[k] (centralizer {(D.sumCongr E).val}).HeckeFunctionAlgebra k :=
  LinearMap.mk₂ k
    (fun f g ↦ ⟨_, (biInvariant_inductionProductFun D E k f g).isHeckeFunction⟩)
    (fun f₁ f₂ g ↦ HeckeFunctionAlgebra.ext fun x ↦ by
      simp [inductionProductFun, externalProduct, add_mul, Pi.single_add, Finset.sum_add_distrib,
        mul_add])
    (fun c f g ↦ HeckeFunctionAlgebra.ext fun x ↦ by
      simp [inductionProductFun, externalProduct, Finset.mul_sum, Finset.sum_apply, mul_assoc,
        mul_left_comm c, Pi.single_apply])
    (fun f g₁ g₂ ↦ HeckeFunctionAlgebra.ext fun x ↦ by
      simp [inductionProductFun, externalProduct, mul_add, Pi.single_add, Finset.sum_add_distrib])
    (fun c f g ↦ HeckeFunctionAlgebra.ext fun x ↦ by
      simp [inductionProductFun, externalProduct, Finset.mul_sum, Finset.sum_apply, mul_assoc,
        mul_left_comm c, Pi.single_apply])

variable {k}

/-- **The defining formula of the induction product**:
`(f ∘ g)(x) = |L|⁻² ∑_{l, l' ∈ L} ∑_{σ, τ} [σ ⊕ τ = l x l'] f(σ) g(τ)`, where `L` is the centralizer
of `D ⊕ E`. -/
theorem inductionProduct_apply (f : (centralizer {D.val}).HeckeFunctionAlgebra k)
    (g : (centralizer {E.val}).HeckeFunctionAlgebra k) (x : Perm (α ⊕ β)) :
    D.inductionProduct E k f g x =
      ((Fintype.card (centralizer {(D.sumCongr E).val}) : k) ^ 2)⁻¹ *
        ∑ l : centralizer {(D.sumCongr E).val}, ∑ l' : centralizer {(D.sumCongr E).val},
          ∑ a, ∑ b, (Pi.single (Perm.sumCongr a b) (f a * g b) : Perm (α ⊕ β) → k)
            (l * x * l') := by
  simp [inductionProduct, inductionProductFun, externalProduct, Finset.sum_apply]

variable [CharZero k] (hα : Fintype.card α = 2 * m) (hβ : Fintype.card β = 2 * n)

/-- **The characteristic `ch'` is multiplicative for the induction product**:
`ch'(f ∘ g) = ch'(f) ch'(g)`, where `ch'` is taken relative to `D ⊕ E` on the left and relative to
`D` and to `E` on the right. -/
theorem cosetTypeCharacteristic_inductionProduct
    (f : (centralizer {D.val}).HeckeFunctionAlgebra k)
    (g : (centralizer {E.val}).HeckeFunctionAlgebra k) :
    (D.sumCongr E).cosetTypeCharacteristic (n := m + n) (by rw [Fintype.card_sum, hα, hβ, mul_add])
        k (D.inductionProduct E k f g) =
      stableSymmetricMul k m n (D.cosetTypeCharacteristic hα k f)
        (E.cosetTypeCharacteristic hβ k g) := by
  rw [← cosetTypeCharacteristic_externalProduct D E hα hβ]
  exact cosetTypeCharacteristic_inductionProductFun D E k _ f g

/-- **The characteristic `ch'` is multiplicative for the induction product**, in the ring of
symmetric functions. -/
theorem of_cosetTypeCharacteristic_inductionProduct
    (f : (centralizer {D.val}).HeckeFunctionAlgebra k)
    (g : (centralizer {E.val}).HeckeFunctionAlgebra k) :
    (DirectSum.of _ (m + n) ((D.sumCongr E).cosetTypeCharacteristic (n := m + n)
        (by rw [Fintype.card_sum, hα, hβ, mul_add]) k (D.inductionProduct E k f g)) :
        SymmetricFunction k) =
      DirectSum.of _ m (D.cosetTypeCharacteristic hα k f) *
        DirectSum.of _ n (E.cosetTypeCharacteristic hβ k g) := by
  rw [DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
    cosetTypeCharacteristic_inductionProduct]

/-- **The zonal characteristic of an induction product**: the zonal characteristic `|L|⁻¹ ch'` of
`f ∘ g` is `binom(m + n, m)⁻¹` times the product of the zonal characteristics of `f` and of `g`,
since `|L| = 2 ^ (m + n) (m + n)!` and `|K| |K'| = 2 ^ (m + n) m! n!`. -/
theorem zonalCharacteristic_inductionProduct
    (f : (centralizer {D.val}).HeckeFunctionAlgebra k)
    (g : (centralizer {E.val}).HeckeFunctionAlgebra k) :
    (D.sumCongr E).zonalCharacteristic (n := m + n) (by rw [Fintype.card_sum, hα, hβ, mul_add]) k
        (D.inductionProduct E k f g) =
      ((m + n).choose m : k)⁻¹ • stableSymmetricMul k m n (D.zonalCharacteristic hα k f)
        (E.zonalCharacteristic hβ k g) := by
  rw [zonalCharacteristic_apply, zonalCharacteristic_apply, zonalCharacteristic_apply,
    D.cosetTypeCharacteristic_inductionProduct E hα hβ]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  congr 1
  -- `|L| = binom(m + n, m) |K| |K'|`, from `(m + n)! = binom(m + n, m) m! n!`.
  have h : ((m + n)! : k) = (m + n).choose m * m ! * n ! := by
    rw [Nat.choose_symm_add]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial m n).symm
  have hc : ((m + n).choose m : k) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right m n)).ne'
  rw [h, pow_add]
  field_simp

end Field

end TauCeti.PerfectMatching
