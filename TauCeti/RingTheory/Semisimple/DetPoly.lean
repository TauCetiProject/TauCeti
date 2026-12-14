/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Polynomial
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.RingTheory.Semisimple.Charpoly
import TauCeti.Algebra.Algebra.Tower

/-!
# Determinant polynomials classify semisimple modules

Let `A` be an algebra over a field `k` with a finite basis `b`, and let `M` be a
finite-dimensional `A`-module. The determinant polynomial `LinearMap.detPoly` of the action
`Algebra.lsmul k k M` with respect to `b` is the polynomial `Det_{A|M}` in the coordinates of `b`
whose value at the coordinates of `a` is `det (a | M)`. This file proves that it determines a
finite-dimensional semisimple module up to isomorphism, over any field and with no hypothesis on
the centre of `A` (`IsSemisimpleModule.nonempty_linearEquiv_iff_detPoly_eq`). In particular, two
finite-dimensional representations `C →ₐ[k] Module.End k M` of a semisimple `k`-algebra `C` are
isomorphic exactly when their determinant polynomials agree (`AlgHom.detPoly_toLinearMap_eq_iff`).

After a field extension `K / k` the same holds for finite-dimensional modules over `K ⊗[k] C`
whenever `K ⊗[k] C` is semisimple, with determinant polynomials computed in the coordinates of a
basis of `C` (`TauCeti.nonempty_linearEquiv_tensorProduct_iff_detPoly_eq`). By the instances
`TauCeti.isSemisimpleRing_tensorProduct_of_isSeparable_center` and
`TauCeti.isSemisimpleRing_tensorProduct_of_perfectField` (in
`TauCeti.RingTheory.Semisimple.BaseChange`), this is the case when `C` is finite-dimensional and
semisimple and either its centre is separable over `k` or `k` is perfect. This is the
classification behind Kottwitz's determinant condition on the Lie algebra of an abelian scheme
with an action of an order.

In characteristic zero the trace function `a ↦ tr (a | M)` determines the representation as well
(`AlgHom.forall_trace_eq_iff`, in `TauCeti.RingTheory.Semisimple.Trace.Basic`). In characteristic
`p` it does not: `k ^ p` and `0`, with `k` acting by scalars, both have trace function zero, while
their determinant polynomials are `X ^ p` and `1`.

The proof goes through characteristic polynomials. Since `1 : A` acts as the identity, the
characteristic polynomial of `a` on `M` is the value of the determinant polynomial at the
coordinates of `X • 1 - a` (`LinearMap.aeval_detPoly_eq_charpoly`). A finite-dimensional
semisimple module is determined by the characteristic polynomials of all elements of `A`, over any
field (`IsSemisimpleModule.nonempty_linearEquiv_of_forall_charpoly_eq`).

## Main results

* `IsSemisimpleModule.nonempty_linearEquiv_iff_detPoly_eq`: finite-dimensional semisimple modules
  over a finite-dimensional algebra are isomorphic if and only if their determinant polynomials
  agree.
* `AlgHom.detPoly_toLinearMap_eq_iff`: two finite-dimensional representations of a semisimple
  algebra with a finite basis have the same determinant polynomial if and only if a linear
  equivalence intertwines them.
* `TauCeti.nonempty_linearEquiv_tensorProduct_iff_detPoly_eq`: for a `k`-algebra `C` with a finite
  basis and a field extension `K / k` such that `K ⊗[k] C` is semisimple (for instance when `C` is
  semisimple with separable centre), finite-dimensional `K ⊗[k] C`-modules are isomorphic if and
  only if their determinant polynomials, in the coordinates of a basis of `C`, agree.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, London Math. Soc.
  Monographs 36 (2013), Proposition 1.1.2.16, p. 18, and Remark 1.1.2.11, p. 14.
* J. S. Milne, *Introduction to Shimura varieties*, Proposition 8.1 and Remark 8.2, p. 79.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §5, p. 390.
-/

public section

open Module

namespace IsSemisimpleModule

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [FiniteDimensional k M] [IsSemisimpleModule A M] [AddCommGroup N] [Module k N] [Module A N]
  [IsScalarTower k A N] [FiniteDimensional k N] [IsSemisimpleModule A N]

/-- **Determinant polynomials classify semisimple modules.** Over an algebra `A` over a field `k`
with a finite basis `b`, two finite-dimensional semisimple `A`-modules are isomorphic if and only
if the determinant polynomials of the actions of `A` on them, with respect to `b`, agree. There is
no hypothesis on the characteristic of `k` or on the centre of `A`. -/
theorem nonempty_linearEquiv_iff_detPoly_eq (b : Basis ι k A) :
    Nonempty (M ≃ₗ[A] N) ↔
      (Algebra.lsmul k k M).toLinearMap.detPoly b =
        (Algebra.lsmul k k N).toLinearMap.detPoly b := by
  refine ⟨fun ⟨e⟩ ↦ LinearMap.detPoly_congr _ _ (e.restrictScalars k) fun a ↦ ?_,
    fun h ↦ nonempty_linearEquiv_of_forall_charpoly_eq (k := k) fun a ↦ ?_⟩
  · ext x
    simp
  · have hM := LinearMap.aeval_detPoly_eq_charpoly (Algebra.lsmul k k M).toLinearMap b
      (map_one (Algebra.lsmul k k M)) a
    have hN := LinearMap.aeval_detPoly_eq_charpoly (Algebra.lsmul k k N).toLinearMap b
      (map_one (Algebra.lsmul k k N)) a
    rw [h] at hM
    exact hM.symm.trans hN

end IsSemisimpleModule

namespace AlgHom

variable {k C : Type*} [Field k] [Ring C] [Algebra k C]
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [IsSemisimpleRing C] [FiniteDimensional k M] [FiniteDimensional k N]

/-- **Determinant polynomials classify representations of a semisimple algebra.** Let `C` be a
semisimple algebra over a field `k` with a finite basis `b`. Two finite-dimensional
representations `φ` and `ψ` of `C` have the same determinant polynomial with respect to `b` if and
only if some `k`-linear equivalence intertwines them. This holds in every characteristic and with
no separability hypothesis on the centre of `C`. -/
theorem detPoly_toLinearMap_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : C →ₐ[k] Module.End k M) (ψ : C →ₐ[k] Module.End k N) (b : Basis ι k C) :
    φ.toLinearMap.detPoly b = ψ.toLinearMap.detPoly b ↔
      ∃ f : M ≃ₗ[k] N, ∀ a x, f (φ a x) = ψ a (f x) := by
  let := Module.compHom M φ.toRingHom
  let := Module.compHom N ψ.toRingHom
  have := φ.isScalarTower_compHom (M := M)
  have := ψ.isScalarTower_compHom (M := N)
  rw [exists_linearEquiv_iff_nonempty_linearEquiv,
    IsSemisimpleModule.nonempty_linearEquiv_iff_detPoly_eq b, φ.lsmul_compHom, ψ.lsmul_compHom]

end AlgHom

namespace TauCeti

open scoped TensorProduct

variable {k C K : Type*} [Field k] [Ring C] [Algebra k C] [Field K] [Algebra k K]
  [IsSemisimpleRing (K ⊗[k] C)]
  {M N : Type*} [AddCommGroup M] [Module K M] [Module (K ⊗[k] C) M]
  [IsScalarTower K (K ⊗[k] C) M] [FiniteDimensional K M] [AddCommGroup N] [Module K N]
  [Module (K ⊗[k] C) N] [IsScalarTower K (K ⊗[k] C) N] [FiniteDimensional K N]

/-- **Determinant polynomials classify modules over a scalar extension.** Let `C` be an algebra
over a field `k` with a finite basis `b`, and let `K / k` be a field extension such that
`K ⊗[k] C` is semisimple. Two finite-dimensional modules over `K ⊗[k] C` are isomorphic if and
only if their determinant polynomials agree, as polynomials over `K` in the coordinates of `b`
(that is, with respect to the basis `1 ⊗ b` of `K ⊗[k] C` over `K`).

The semisimplicity hypothesis is discharged by
`TauCeti.isSemisimpleRing_tensorProduct_of_isSeparable_center` when `C` is finite-dimensional and
semisimple with separable centre, and by `TauCeti.isSemisimpleRing_tensorProduct_of_perfectField`
when `C` is finite-dimensional and semisimple and `k` is perfect. -/
theorem nonempty_linearEquiv_tensorProduct_iff_detPoly_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι k C) :
    Nonempty (M ≃ₗ[K ⊗[k] C] N) ↔
      (Algebra.lsmul K K M).toLinearMap.detPoly (Algebra.TensorProduct.basis K b) =
        (Algebra.lsmul K K N).toLinearMap.detPoly (Algebra.TensorProduct.basis K b) :=
  IsSemisimpleModule.nonempty_linearEquiv_iff_detPoly_eq _

end TauCeti
