/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Polynomial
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
This is the classification behind Kottwitz's determinant condition on the Lie algebra of an
abelian scheme with an action of an order.

In characteristic zero the trace function `a ↦ tr (a | M)` determines the representation as well
(`AlgHom.forall_trace_eq_iff`). In characteristic `p` it does not: `k ^ p` and `0`, with `k`
acting by scalars, both have trace function zero, while their determinant polynomials are `X ^ p`
and `1`.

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
* `AlgHom.forall_trace_eq_iff`: in characteristic zero, two finite-dimensional representations of a
  semisimple algebra have the same traces if and only if a linear equivalence intertwines them.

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

/-- The `C`-module structures defined by two representations `φ` and `ψ` are isomorphic exactly
when a `k`-linear equivalence intertwines `φ` and `ψ`. -/
private theorem exists_linearEquiv_iff (φ : C →ₐ[k] Module.End k M)
    (ψ : C →ₐ[k] Module.End k N) :
    letI := Module.compHom M φ.toRingHom
    letI := Module.compHom N ψ.toRingHom
    (∃ f : M ≃ₗ[k] N, ∀ a x, f (φ a x) = ψ a (f x)) ↔ Nonempty (M ≃ₗ[C] N) := by
  let := Module.compHom M φ.toRingHom
  let := Module.compHom N ψ.toRingHom
  have := φ.isScalarTower_compHom (M := M)
  have := ψ.isScalarTower_compHom (M := N)
  -- For `Module.compHom M φ.toRingHom`, the scalar action `a • x` is `φ a x` by definition.
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨{ f with map_smul' := hf }⟩, fun ⟨e⟩ ↦ ⟨e.restrictScalars k, e.map_smul⟩⟩

variable [IsSemisimpleRing C] [FiniteDimensional k M] [FiniteDimensional k N]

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
  rw [exists_linearEquiv_iff, IsSemisimpleModule.nonempty_linearEquiv_iff_detPoly_eq b]
  -- For these module structures `Algebra.lsmul k k M` is `φ`, and `Algebra.lsmul k k N` is `ψ`,
  -- by definition of `Module.compHom`.
  rfl

/-- **Traces classify representations of a semisimple algebra in characteristic zero.** Over a
field `k` of characteristic zero, two finite-dimensional representations `φ` and `ψ` of a
semisimple `k`-algebra have the same trace at every element if and only if some `k`-linear
equivalence intertwines them. -/
theorem forall_trace_eq_iff [CharZero k] (φ : C →ₐ[k] Module.End k M)
    (ψ : C →ₐ[k] Module.End k N) :
    (∀ a, LinearMap.trace k M (φ a) = LinearMap.trace k N (ψ a)) ↔
      ∃ f : M ≃ₗ[k] N, ∀ a x, f (φ a x) = ψ a (f x) := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ a ↦ ?_⟩
  · let := Module.compHom M φ.toRingHom
    let := Module.compHom N ψ.toRingHom
    have := φ.isScalarTower_compHom (M := M)
    have := ψ.isScalarTower_compHom (M := N)
    -- For these module structures `Algebra.lsmul k k M a` is `φ a` by definition.
    exact (exists_linearEquiv_iff φ ψ).2
      (IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq (A := C) M N h)
  · have : ψ a = f.conj (φ a) := by
      ext x
      simp [LinearEquiv.conj_apply, hf]
    rw [this, LinearMap.trace_conj']

end AlgHom
