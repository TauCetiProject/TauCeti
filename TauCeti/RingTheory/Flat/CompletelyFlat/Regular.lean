/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import TauCeti.RingTheory.Flat.CompletelyFlat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Homology.BalancedTor.Commutative
import TauCeti.RingTheory.Flat.CompletelyFlat.Torsion

/-!
# Complete flatness and nonzerodivisors

Let `I` be an ideal of a commutative ring `A`, `a ∈ A`, and `N` an `A`-module killed by `I`. If an
`A`-module `M` is `((a) + I)`-completely flat and `a` is a nonzerodivisor on `N`, then `a` is a
nonzerodivisor on `N ⊗[A] M`. Conversely, if `M` is `((a) + I)`-completely faithfully flat and
`Tor₁^A(N, M) = 0`, then `a` is a nonzerodivisor on `N` as soon as it is one on `N ⊗[A] M`.

Both directions compare the sequence `N --a--> N → N ⧸ a N` with its tensor product with `M`. The
modules `N ⧸ a N` and `N[a]` are killed by `(a) + I`, so their higher `Tor` with `M` vanish
(`TauCeti.DerivedDeRham.isCompletelyFlatModule_iff_forall_isTorsionBySet`). For the converse,
`N[a] ⊗[A] M` then injects into `N ⊗[A] M`, where its image is killed by `a`, hence zero, and a
module killed by `(a) + I` vanishes once its tensor product with `M` does, by complete faithful
flatness.

Neither completeness of `M` nor finiteness of `I` is assumed. For `N = A ⧸ I` with `I` finitely
generated projective and `M` derived `((a) + I)`-complete, the first statement is also the case
`m = n = 1`, with no `a`-torsion in `A ⧸ I`, of
`TauCeti.DerivedDeRham.IsCompletelyFlatModule.pow_smul_mem_pow_smul_top`.

For a prism `(A, I)` and `a = p` this says that `(p, I)`-completely flat maps of prisms preserve
`p`-torsion-freeness of `A ⧸ I`, and that faithfully flat ones reflect it.

## Main results

* `TauCeti.DerivedDeRham.IsCompletelyFaithfullyFlatModule.subsingleton_of_tensorProduct`: a module
  killed by `I` vanishes once its tensor product with an `I`-completely faithfully flat module does.
* `TauCeti.DerivedDeRham.IsCompletelyFlatModule.isSMulRegular_tensorProduct`: complete flatness
  preserves nonzerodivisors.
* `TauCeti.DerivedDeRham.IsCompletelyFaithfullyFlatModule.isSMulRegular_of_tensorProduct`: complete
  faithful flatness reflects nonzerodivisors.

## References

* B. Bhatt and J. Lurie, *Absolute prismatic cohomology*, arXiv:2201.06120, Remark 2.1.8.
-/

public section

open CategoryTheory Limits TensorProduct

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

/-- If `N` is killed by `I`, then `N ⧸ a N` is killed by `(a) + I`. -/
private lemma isTorsionBySet_quotient_range_smul {a : A} (hN : Module.IsTorsionBySet A N I) :
    Module.IsTorsionBySet A (N ⧸ LinearMap.range (a • LinearMap.id : N →ₗ[A] N))
      (Ideal.span {a} ⊔ I : Ideal A) := by
  let T := LinearMap.range (a • LinearMap.id : N →ₗ[A] N)
  have hI : Module.IsTorsionBySet A (N ⧸ T) I := by
    intro x r
    obtain ⟨x, rfl⟩ := T.mkQ_surjective x
    rw [← map_smul, @hN x r, map_zero]
  rw [Module.isTorsionBySet_iff_subset_annihilator] at hI ⊢
  refine SetLike.coe_subset_coe.2 (sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    (SetLike.coe_subset_coe.1 hI))
  refine Module.mem_annihilator.2 fun x ↦ ?_
  obtain ⟨x, rfl⟩ := T.mkQ_surjective x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨x, rfl⟩

/-- If `N` is killed by `I`, then the `a`-torsion of `N` is killed by `(a) + I`. -/
private lemma isTorsionBySet_ker_smul {a : A} (hN : Module.IsTorsionBySet A N I) :
    Module.IsTorsionBySet A (LinearMap.ker (a • LinearMap.id : N →ₗ[A] N))
      (Ideal.span {a} ⊔ I : Ideal A) := by
  have hI : Module.IsTorsionBySet A (LinearMap.ker (a • LinearMap.id : N →ₗ[A] N)) I :=
    fun x r ↦ Subtype.ext (@hN x.val r)
  rw [Module.isTorsionBySet_iff_subset_annihilator] at hI ⊢
  refine SetLike.coe_subset_coe.2 (sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    (SetLike.coe_subset_coe.1 hI))
  refine Module.mem_annihilator.2 fun x ↦ Subtype.ext ?_
  rw [Submodule.coe_smul, Submodule.coe_zero]
  simpa only [LinearMap.smul_apply, LinearMap.id_apply] using LinearMap.mem_ker.1 x.property

/-- **Complete faithful flatness detects zero modules.** If `M` is `I`-completely faithfully flat
and `N` is killed by `I`, then `N` vanishes as soon as `N ⊗[A] M` does. -/
theorem IsCompletelyFaithfullyFlatModule.subsingleton_of_tensorProduct
    (h : IsCompletelyFaithfullyFlatModule A I M) (hN : Module.IsTorsionBySet A N I)
    [Subsingleton (N ⊗[A] M)] : Subsingleton N := by
  let := hN.module
  have := hN.isScalarTower (S := A)
  have := (isCompletelyFaithfullyFlatModule_iff.1 h).2
  rw [← Module.FaithfullyFlat.subsingleton_tensorProduct_iff_left (A ⧸ I) N
    (N := (A ⧸ I) ⊗[A] M)]
  exact (AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A ⧸ I) N M).toEquiv.subsingleton

/-- **Complete flatness preserves nonzerodivisors.** Let `N` be killed by an ideal `I` and let `a`
be a nonzerodivisor on `N`. If `M` is `((a) + I)`-completely flat, then `a` is a nonzerodivisor on
`N ⊗[A] M`. -/
theorem IsCompletelyFlatModule.isSMulRegular_tensorProduct {a : A}
    (h : IsCompletelyFlatModule A (Ideal.span {a} ⊔ I) M) (hN : Module.IsTorsionBySet A N I)
    (ha : IsSMulRegular N a) : IsSMulRegular (N ⊗[A] M) a := by
  -- The short exact sequence `0 → N --a--> N → N ⧸ a N → 0`.
  let T := LinearMap.range (a • LinearMap.id : N →ₗ[A] N)
  have hS := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero (a • LinearMap.id : N →ₗ[A] N) T.mkQ
      (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero T).2 ⟨x, rfl⟩))
    (LinearMap.exact_iff.2 (T.ker_mkQ)) (fun x y hxy ↦ ha (by simpa using hxy)) T.mkQ_surjective
  have hT := isTorsionBySet_quotient_range_smul (a := a) hN
  have hinj := hS.rTensor_injective_of_isZero_Tor_one M
    (isZero_Tor_of_isTorsionBySet h hT one_pos)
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
  let g : N →ₗ[A] N := a • LinearMap.id
  let K := LinearMap.ker g
  let T := LinearMap.range g
  -- `Tor₁(a N, M) = 0`, from `0 → a N → N → N ⧸ a N → 0`, as `Tor₂(N ⧸ a N, M) = 0`.
  have hT := isTorsionBySet_quotient_range_smul (a := a) hN
  have hTorT : IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A T)).obj M) :=
    T.shortExact_quotientShortComplex.isZero_Tor_X₁ M
      (isZero_Tor_of_isTorsionBySet h.isCompletelyFlatModule hT two_pos) hTor
  -- Hence `K ⊗ M → N ⊗ M` is injective, by `0 → K → N → N ⧸ K → 0` and `N ⧸ K ≃ a N`.
  have hinj : Function.Injective (K.subtype.rTensor M) :=
    K.shortExact_quotientShortComplex.rTensor_injective_of_isZero_Tor_one M
      (hTorT.of_iso (((Tor (ModuleCat.{u} A) 1).mapIso
        (g.quotKerEquivRange.toModuleIso)).app M))
  -- Its image is killed by `a`, so it vanishes, and `K ⊗ M = 0`.
  have hzero : K.subtype.rTensor M = 0 := by
    refine TensorProduct.ext' fun k m ↦ ha ?_
    have hk : a • (k : N) = 0 := by
      simpa only [g, LinearMap.smul_apply, LinearMap.id_apply] using LinearMap.mem_ker.1 k.property
    simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.zero_apply, smul_zero]
    rw [TensorProduct.smul_tmul', hk, TensorProduct.zero_tmul]
  have : Subsingleton (K ⊗[A] M) :=
    ⟨fun x y ↦ hinj (by simp only [hzero, LinearMap.zero_apply])⟩
  -- `K` is killed by `(a) + I`, so complete faithful flatness gives `K = 0`.
  have hK := isTorsionBySet_ker_smul (a := a) hN
  have := h.subsingleton_of_tensorProduct hK
  intro x y hxy
  have hxy' : x - y ∈ K := by simpa [K, g, smul_sub, sub_eq_zero] using hxy
  exact sub_eq_zero.1 (congrArg Subtype.val (Subsingleton.elim (⟨x - y, hxy'⟩ : K) 0))

end TauCeti.DerivedDeRham
