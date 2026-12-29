/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildHomology.Antisymmetrization
public import TauCeti.RingTheory.HochschildHomology.Bar.ChangeOfRings
public import TauCeti.RingTheory.HochschildHomology.Bar.Tensor

/-!
# Antisymmetrized bar chains

Let `A` be an algebra over a commutative ring `k`, with enveloping algebra `Aᵉ = A ⊗[k] Aᵐᵒᵖ`. The
bar chains `Bₙ(A) = Cₙ(A, A ⊗[k] Aᵐᵒᵖ)` are Hochschild chains with coefficients in the bimodule
`InnerBimodule k A`, so they contain the antisymmetrized chains

`Alt(m; a₁, …, aₙ) = ∑_σ sgn(σ) m ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)`,

where `m ∈ A ⊗ Aᵐᵒᵖ` is the pair of outer factors. This file computes the bar boundary of such a
chain when `A` is commutative, and its image under the equivalence `M ⊗_{Aᵉ} Bₙ(A) ≃ Cₙ(A, M)` for
any algebra `A` and bimodule `M`.

## Main results

* `TauCeti.hochschildBarBoundary_antisymmetrizedHochschildChain`: the boundary of an
  antisymmetrized bar chain of a commutative algebra. It is the Koszul differential of the elements
  `aⱼ ⊗ 1 - 1 ⊗ op aⱼ` of the enveloping algebra.
* `TauCeti.hochschildBarChainsTensorEquiv_tmul_antisymmetrizedHochschildChain`: for every algebra
  `A` and bimodule `M`, `M ⊗_{Aᵉ} -` sends `x ⊗ Alt(1 ⊗ 1; a)` to the antisymmetrized Hochschild
  chain `Alt(x; a)`.
* `TauCeti.hochschildBarChainsSemilinearMap_antisymmetrizedHochschildChain`: a map `φ` of algebras
  over a map of ground rings sends `Alt(m; a)` to `Alt(e(m); φ ∘ a)`, for the induced map `e` of
  enveloping algebras.

## References

* J.-L. Loday, *Cyclic Homology*, §1.3.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
-/

public section

open MulOpposite
open scoped TensorProduct

universe u

namespace TauCeti

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- **The boundary of an antisymmetrized bar chain** of a commutative algebra:

`b'(∑_σ sgn(σ) m ⊗ a_σ(0) ⊗ ⋯ ⊗ a_σ(n)) = ∑ⱼ (-1)ʲ (aⱼ ⊗ 1 - 1 ⊗ op aⱼ) • Alt(m; a₀, …, âⱼ, …, aₙ)`,

where `m ∈ A ⊗ Aᵐᵒᵖ` is the pair of outer factors. This is the Koszul differential of the elements
`aⱼ ⊗ 1 - 1 ⊗ op aⱼ` of the enveloping algebra. -/
theorem hochschildBarBoundary_antisymmetrizedHochschildChain (n : ℕ) (m : InnerBimodule k A)
    (a : Fin (n + 1) → A) :
    hochschildBarBoundary k A n (antisymmetrizedHochschildChain k A _ (n + 1) m a) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • (a j ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op (a j)) •
        antisymmetrizedHochschildChain k A _ n m (j.removeNth a) := by
  rw [hochschildBarBoundary_apply, hochschildBoundary_antisymmetrizedHochschildChain_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  rw [InnerBimodule.op_smul_sub_smul, antisymmetrizedHochschildChain_apply,
    antisymmetrizedHochschildChain_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_comm, TensorProduct.smul_tmul']

section Tensor

variable {k A M : Type u} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

-- The right action `x (a ⊗ op b) = b x a` of the enveloping algebra on a bimodule.
attribute [local instance 10] envelopingRightModule

/-- Tensoring with a bimodule `M` sends the antisymmetrized bar chain
`∑_σ sgn(σ) 1 ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n) ⊗ 1` to the antisymmetrized Hochschild chain: the equivalence
`M ⊗_{Aᵉ} Bₙ(A) ≃ Cₙ(A, M)` sends `x ⊗ Alt(1 ⊗ 1; a)` to `Alt(x; a)`. -/
@[simp]
theorem hochschildBarChainsTensorEquiv_tmul_antisymmetrizedHochschildChain (n : ℕ) (x : M)
    (a : Fin n → A) :
    hochschildBarChainsTensorEquiv k A M n (BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) x
        (antisymmetrizedHochschildChain k A (InnerBimodule k A) n (.of 1) a)) =
      antisymmetrizedHochschildChain k A M n x a := by
  have h₁ : (1 : A ⊗[k] Aᵐᵒᵖ) = (1 : A) ⊗ₜ[k] op (1 : A) := by
    rw [op_one, Algebra.TensorProduct.one_def]
  rw [antisymmetrizedHochschildChain_apply, antisymmetrizedHochschildChain_apply,
    BalancedTensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [BalancedTensorProduct.tmul_units_smul, map_zsmul_unit, h₁,
    hochschildBarChainsTensorEquiv_tmul, op_one, one_smul, one_smul]

end Tensor

section ChangeOfRings

variable {k k' A A' : Type u} [CommRing k] [CommRing k'] [Ring A] [Algebra k A] [Ring A']
  [Algebra k' A']

/-- The map of bar chains induced by a change of rings `φ : A → A'` over `σ : k → k'` sends the
antisymmetrized bar chain of `a₁, …, aₙ` with outer factors `m` to that of `φ(a₁), …, φ(aₙ)` with
outer factors `e(m)`, where `e` is the induced map of enveloping algebras. -/
@[simp]
theorem hochschildBarChainsSemilinearMap_antisymmetrizedHochschildChain (σ : k →+* k')
    (φ : A →+* A') (hφ : φ.comp (algebraMap k A) = (algebraMap k' A').comp σ)
    (e : A ⊗[k] Aᵐᵒᵖ →+* A' ⊗[k'] A'ᵐᵒᵖ) (he : ∀ a b, e (a ⊗ₜ op b) = φ a ⊗ₜ op (φ b)) (n : ℕ)
    (m : InnerBimodule k A) (a : Fin n → A) :
    hochschildBarChainsSemilinearMap σ φ hφ e he n
        (antisymmetrizedHochschildChain k A (InnerBimodule k A) n m a) =
      antisymmetrizedHochschildChain k' A' (InnerBimodule k' A') n (.of (e m.toEnveloping))
        (φ ∘ a) := by
  rw [hochschildBarChainsSemilinearMap_eq_hochschildChainsSemilinearMap,
    hochschildChainsSemilinearMap_antisymmetrizedHochschildChain]
  exact congrArg (antisymmetrizedHochschildChain k' A' _ n · (φ ∘ a))
    (InnerBimodule.semilinearMap_of σ φ hφ e he m.toEnveloping)

end ChangeOfRings

end TauCeti
