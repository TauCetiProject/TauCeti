/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import TauCeti.RingTheory.Flat.CompletelyFlat
import Mathlib.RingTheory.Regular.Category
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Homology.BalancedTor.Commutative
import TauCeti.Algebra.Module.Torsion.Ideal.Power
import TauCeti.RingTheory.Flat.CompletelyFlat.Torsion

/-!
# Complete flatness and nonzerodivisors

Let `I` be an ideal of a commutative ring `A`, `a ∈ A`, and `N` an `A`-module killed by `I`. If an
`A`-module `M` is `((a) + I)`-completely flat and `a` is a nonzerodivisor on `N`, then `a` is a
nonzerodivisor on `N ⊗[A] M`. Conversely, if `M` is `((a) + I)`-completely faithfully flat and
`Tor₁^A(N, M) = 0`, then `a` is a nonzerodivisor on `N` as soon as it is one on `N ⊗[A] M`.

Both directions compare the sequence `N --a--> N → N ⧸ a N` with its tensor product with `M`. The
module `N ⧸ a N` is killed by `(a) + I`, so its higher `Tor` with `M` vanish
(`TauCeti.DerivedDeRham.isCompletelyFlatModule_iff_forall_isTorsionBySet`). If `a` is a
nonzerodivisor on `N`, then `Tor₁^A(N ⧸ a N, M) = 0` shows that `a` is one on `N ⊗[A] M`. For the
converse, `Tor₁^A(N, M) = 0` and `Tor₂^A(N ⧸ a N, M) = 0` give `Tor₁^A(a N, M) = 0`. As
`N ⧸ N[a] ≃ a N`, the map `N[a] ⊗[A] M → N ⊗[A] M` is injective. Its image is killed by `a`, hence
zero, so `N[a] ⊗[A] M = 0`. Finally `N[a]` is killed by `(a) + I`, so it vanishes by complete
faithful flatness
(`TauCeti.DerivedDeRham.IsCompletelyFaithfullyFlatModule.subsingleton_of_tensorProduct`).

Neither completeness of `M` nor finiteness of `I` is assumed. For `N = A ⧸ I` with `I` finitely
generated projective and `M` derived `((a) + I)`-complete, the first statement is also the case
`m = n = 1`, with no `a`-torsion in `A ⧸ I`, of
`TauCeti.DerivedDeRham.IsCompletelyFlatModule.pow_smul_mem_pow_smul_top`.

For a map of prisms `(A, I) → (B, J)`, `a = p` and `N = A ⧸ I`, this says that `(p, I)`-complete
flatness of `B` preserves `p`-torsion-freeness of `A ⧸ I`, and that `(p, I)`-complete faithful
flatness reflects it. There the hypothesis `Tor₁^A(A ⧸ I, B) = 0` of the converse is supplied by
`Ideal.isZero_Tor_one_quotient_of_invertible_map`.

## Main results

* `TauCeti.DerivedDeRham.IsCompletelyFlatModule.isSMulRegular_tensorProduct`: complete flatness
  preserves nonzerodivisors.
* `TauCeti.DerivedDeRham.IsCompletelyFaithfullyFlatModule.isSMulRegular_of_tensorProduct`: complete
  faithful flatness reflects nonzerodivisors when `Tor₁^A(N, M) = 0`.

## References

* B. Bhatt and J. Lurie, *Absolute prismatic cohomology*, arXiv:2201.06120, Remark 2.1.8.
-/

public section

open CategoryTheory Limits TensorProduct
open scoped Pointwise

universe u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {I : Ideal A} {M : ModuleCat.{u} A}
  {N : Type u} [AddCommGroup N] [Module A N]

/-- The higher `Tor` of an `I`-completely flat module `M` with a module killed by `I`, with the
module killed by `I` as the first argument. -/
private lemma isZero_Tor_of_isTorsionBySet (h : IsCompletelyFlatModule A I M)
    (hN : Module.IsTorsionBySet A N I) {n : ℕ} (hn : 0 < n) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj (.of A N)).obj M) :=
  (isCompletelyFlatModule_iff_forall_isTorsionBySet.1 h (.of A N) hN n hn).of_iso
    (((torSwapIso A n).app M).app (.of A N)).symm

/-- **Complete flatness preserves nonzerodivisors.** Let `N` be killed by an ideal `I` and let `a`
be a nonzerodivisor on `N`. If `M` is `((a) + I)`-completely flat, then `a` is a nonzerodivisor on
`N ⊗[A] M`. -/
theorem IsCompletelyFlatModule.isSMulRegular_tensorProduct {a : A}
    (h : IsCompletelyFlatModule A (Ideal.span {a} ⊔ I) M) (hN : Module.IsTorsionBySet A N I)
    (ha : IsSMulRegular N a) : IsSMulRegular (N ⊗[A] M) a := by
  -- Tensor the short exact sequence `0 → N --a--> N → N ⧸ a N → 0` with `M`.
  have hS := IsSMulRegular.smulShortComplex_shortExact (M := .of A N) ha
  have hinj : Function.Injective ((a • LinearMap.id : N →ₗ[A] N).rTensor M) :=
    hS.rTensor_injective_of_isZero_Tor_one M
      (isZero_Tor_of_isTorsionBySet h (hN.quotSMulTop a) one_pos)
  intro x y hxy
  refine hinj ?_
  simpa [LinearMap.rTensor_smul] using hxy

/-- **Complete faithful flatness reflects nonzerodivisors.** Let `N` be killed by an ideal `I`, let
`M` be `((a) + I)`-completely faithfully flat, and suppose that `Tor₁^A(N, M) = 0`. If `a` is a
nonzerodivisor on `N ⊗[A] M`, then it is a nonzerodivisor on `N`. -/
theorem IsCompletelyFaithfullyFlatModule.isSMulRegular_of_tensorProduct {a : A}
    (h : IsCompletelyFaithfullyFlatModule A (Ideal.span {a} ⊔ I) M)
    (hN : Module.IsTorsionBySet A N I)
    (hTor : IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A N)).obj M))
    (ha : IsSMulRegular (N ⊗[A] M) a) : IsSMulRegular N a := by
  let g := DistribSMul.toLinearMap A N a
  let K := Submodule.torsionBy A N a
  let T := a • (⊤ : Submodule A N)
  -- `Tor₁(a N, M) = 0`, from `0 → a N → N → N ⧸ a N → 0`, as `Tor₂(N ⧸ a N, M) = 0`.
  have hTorT : IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A T)).obj M) :=
    T.shortExact_quotientShortComplex.isZero_Tor_X₁ M
      (isZero_Tor_of_isTorsionBySet h.isCompletelyFlatModule (hN.quotSMulTop a) two_pos) hTor
  -- Hence `K ⊗ M → N ⊗ M` is injective, by `0 → K → N → N ⧸ K → 0` and `N ⧸ K ≃ a N`.
  let e : (N ⧸ K) ≃ₗ[A] T :=
    g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (LinearMap.range_eq_map g))
  have hinj : Function.Injective (K.subtype.rTensor M) :=
    K.shortExact_quotientShortComplex.rTensor_injective_of_isZero_Tor_one M
      (hTorT.of_iso (((Tor (ModuleCat.{u} A) 1).mapIso e.toModuleIso).app M))
  -- Its image is killed by `a`, so it vanishes, and `K ⊗ M = 0`.
  have hzero : K.subtype.rTensor M = 0 := by
    refine TensorProduct.ext' fun k m ↦ ha ?_
    simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.zero_apply, smul_zero]
    rw [TensorProduct.smul_tmul', Submodule.smul_coe_torsionBy, TensorProduct.zero_tmul]
  have : Subsingleton (K ⊗[A] M) :=
    ⟨fun x y ↦ hinj (by simp only [hzero, LinearMap.zero_apply])⟩
  -- `K` is killed by `(a) + I`, so complete faithful flatness gives `K = 0`.
  have := h.subsingleton_of_tensorProduct (hN.torsionBy a)
  exact (isSMulRegular_iff_torsionBy_eq_bot N a).2 (Submodule.eq_bot_of_subsingleton (p := K))

end TauCeti.DerivedDeRham
