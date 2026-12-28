/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import TauCeti.RingTheory.Discriminant.Regular
import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Pi

/-!
# Traces on modules over a simple algebra

Let `A` be an algebra over a field `k`. Two semisimple `A`-modules `M` and `N` which are isotypic
of the same type `S`, that is, direct sums of copies of one module `S`, have proportional traces:

`dim_k N • tr(a | M) = dim_k M • tr(a | N)`

for every `a : A` (`IsIsotypicOfType.finrank_nsmul_trace_lsmul_eq`). Indeed, if `M ≅ Sⁿ` then
`tr(a | M) = n • tr(a | S)` and `dim_k M = n • dim_k S`.

Over a simple Artinian ring `A`, for instance a finite-dimensional simple `k`-algebra, every
module is isotypic of the type of a minimal left ideal, the regular module `A` included. So every
`A`-module `M` has trace proportional to the regular trace:

`dim_k A • tr(a | M) = dim_k M • tr_k(L_a)`

(`IsSimpleRing.finrank_nsmul_trace_lsmul_eq`), where `L_a` is left multiplication by `a` on `A`.
This holds for every simple `k`-algebra `A`, with no finiteness assumed: if `A` or `M` is not
finite-dimensional, both sides vanish. A single
proportionality of this kind fails for semisimple algebras which are not simple, such as `k × k`
acting on `k` through the first factor.

The second half of the file takes Gram determinants. For a basis `b` of `A`, indexed by a type
with `m` elements, and a `k`-linear map `σ : A → A`, the trace form of `M` twisted by `σ` has

`m ^ m · det (tr(b i * σ (b j) | M)) = (dim_k M) ^ m · det σ · disc(b)`

(`IsSimpleRing.card_pow_mul_det_trace_lsmul_mul`), where `disc(b)` is the regular discriminant
`Algebra.regularDiscr k b`. When `σ` is an involution, `det σ = ±1`, so over an ordered field

`m ^ m · |det (tr(b i * σ (b j) | M))| = (dim_k M) ^ m · |disc(b)|`

(`IsSimpleRing.card_pow_mul_abs_det_trace_lsmul_mul`). The involution need not be an algebra
anti-automorphism, nor preserve any lattice.

This is the comparison of Masser and Wüstholz between the two discriminants of the endomorphism
order `O` of an isotypic abelian variety `A` of dimension `g`: its regular discriminant, and the
Gram determinant of the form `(x, y) ↦ Tr(x y†)` defined by the trace `Tr` on the rational first
homology, of dimension `2 g`, and the Rosati involution `†` of a polarization. There `m` is the
rank of `O`, and the identity reads `(2 g) ^ m |disc O| = m ^ m D(O)`.

## Main results

* `IsIsotypicOfType.finrank_nsmul_trace_lsmul_eq`: modules isotypic of the same type have
  proportional traces.
* `IsSimpleRing.finrank_nsmul_trace_lsmul_eq`: over a simple algebra, the trace on any module is
  proportional to the regular trace.
* `IsSimpleRing.card_pow_mul_det_trace_lsmul_mul`: the Gram determinant of the trace form of a
  module, twisted by a linear map `σ`, in terms of the regular discriminant and `det σ`.
* `IsSimpleRing.card_pow_mul_abs_det_trace_lsmul_mul`: its absolute value, for an involution `σ`.

## References

* D. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math. IHÉS 81
  (1995), §5, Lemma 5.2.
-/

public section

open Module LinearMap

section Isotypic

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
variable {M N : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- **Isotypic modules of the same type have proportional traces.** If `M` and `N` are semisimple
`A`-modules all of whose simple submodules are isomorphic to `S`, then
`dim_k N • tr(a | M) = dim_k M • tr(a | N)` for every `a : A`. If `M` or `N` is not
finite-dimensional, its trace and dimension are both `0`. -/
theorem IsIsotypicOfType.finrank_nsmul_trace_lsmul_eq {S : Type*} [AddCommGroup S] [Module A S]
    [IsSemisimpleModule A M] [IsSemisimpleModule A N] (hM : IsIsotypicOfType A M S)
    (hN : IsIsotypicOfType A N S) (a : A) :
    finrank k N • trace k M (Algebra.lsmul k k M a) =
      finrank k M • trace k N (Algebra.lsmul k k N a) := by
  rcases subsingleton_or_nontrivial M with hM0 | hM0
  · have hd : finrank k M = 0 := finrank_zero_of_subsingleton
    rw [Subsingleton.elim (Algebra.lsmul k k M a) 0, map_zero, hd, smul_zero, zero_smul]
  -- Replace `S`, which carries no `k`-structure, by a simple submodule `T` of `M`, isomorphic to
  -- `S`; as an `A`-submodule, `T` is a `k`-module.
  obtain ⟨T, hT⟩ := IsAtomic.exists_atom (Submodule A M)
  have := isSimpleModule_iff_isAtom.mpr hT
  have eT : S ≃ₗ[A] T := (hM T).some.symm
  replace hM := hM.of_linearEquiv_type eT
  replace hN := hN.of_linearEquiv_type eT
  by_cases hMf : Module.Finite k M
  swap
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hMf, finrank_of_not_finite hMf]
    simp
  by_cases hNf : Module.Finite k N
  swap
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hNf, finrank_of_not_finite hNf]
    simp
  have := Module.Finite.of_restrictScalars_finite k A M
  have := Module.Finite.of_restrictScalars_finite k A N
  obtain ⟨p, ⟨eM⟩⟩ := hM.linearEquiv_fun
  obtain ⟨q, ⟨eN⟩⟩ := hN.linearEquiv_fun
  rw [eM.trace_lsmul_eq_nsmul_of_pi, eN.trace_lsmul_eq_nsmul_of_pi,
    (eM.restrictScalars k).finrank_eq, (eN.restrictScalars k).finrank_eq,
    finrank_fun_eq_nat_card_mul, finrank_fun_eq_nat_card_mul, smul_smul, smul_smul]
  simp only [Nat.card_fin, Fintype.card_fin]
  congr 1
  ring

end Isotypic

namespace IsSimpleRing

section Trace

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [IsSimpleRing A]
variable (M : Type*) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- **The trace on a module over a simple algebra is proportional to the regular trace.** For
every module `M` over a simple `k`-algebra `A` and every `a : A`,
`dim_k A • tr(a | M) = dim_k M • tr_k(L_a)`, where `L_a` is left multiplication by `a` on `A`.
If `A` or `M` is not finite-dimensional, both sides vanish. -/
theorem finrank_nsmul_trace_lsmul_eq (a : A) :
    finrank k A • trace k M (Algebra.lsmul k k M a) =
      finrank k M • trace k A (LinearMap.mulLeft k a) := by
  by_cases hA : Module.Finite k A
  swap
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hA, finrank_of_not_finite hA]
    simp
  have := IsArtinianRing.of_finite k A
  -- Both `M` and the regular module are isotypic of the type of a minimal left ideal `S`.
  obtain ⟨-, -, S, hS, -⟩ := (isIsotypic A A).linearEquiv_fun
  have hMS := (isIsotypic A A).isIsotypicOfType M S
  have hAS := (isIsotypic A A).isIsotypicOfType A S
  rw [← TauCeti.Algebra.lsmul_eq_mulLeft a]
  exact hMS.finrank_nsmul_trace_lsmul_eq (k := k) hAS a

end Trace

section Discriminant

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [IsSimpleRing A]
variable (M : Type*) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The twisted trace form of a module over a simple algebra.** Let `b` be a basis of a simple
`k`-algebra `A`, indexed by a type with `m` elements, so that `m = dim_k A`, and let `σ` be a
`k`-linear endomorphism of `A`. For every `A`-module `M`, the Gram determinant of
`(x, y) ↦ tr(x * σ y | M)` in `b` satisfies
`m ^ m · det (tr(b i * σ (b j) | M)) = (dim_k M) ^ m · det σ · disc(b)`, where `disc(b)` is the
regular discriminant of `b`. -/
theorem card_pow_mul_det_trace_lsmul_mul (b : Basis ι k A) (σ : A →ₗ[k] A) :
    (Fintype.card ι : k) ^ Fintype.card ι *
        (Matrix.of fun i j ↦ trace k M (Algebra.lsmul k k M (b i * σ (b j)))).det =
      (finrank k M : k) ^ Fintype.card ι * (LinearMap.det σ * Algebra.regularDiscr k b) := by
  have hm : finrank k A = Fintype.card ι := finrank_eq_card_basis b
  -- Scaled by `m`, the twisted trace form of `M` is `dim_k M` times the twisted regular trace form,
  -- whose matrix is the matrix of the regular trace form times the matrix of `σ`.
  have hgram : (Fintype.card ι : k) •
      (Matrix.of fun i j ↦ trace k M (Algebra.lsmul k k M (b i * σ (b j)))) =
        (finrank k M : k) • (BilinForm.toMatrix b (Algebra.regularTraceForm k A) *
          LinearMap.toMatrix b b σ) := by
    rw [← BilinForm.toMatrix_compRight]
    ext i j
    have h := finrank_nsmul_trace_lsmul_eq (k := k) M (b i * σ (b j))
    rw [hm, nsmul_eq_mul, nsmul_eq_mul] at h
    simpa only [Matrix.smul_apply, Matrix.of_apply, BilinForm.toMatrix_apply,
      BilinForm.compRight_apply, Algebra.regularTraceForm_apply, TauCeti.Algebra.lmul_eq_lsmul,
      TauCeti.Algebra.lsmul_eq_mulLeft, smul_eq_mul] using h
  have := congrArg Matrix.det hgram
  rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_mul,
    LinearMap.det_toMatrix, ← Algebra.regularDiscr_eq_det_toMatrix_regularTraceForm] at this
  rw [this, mul_comm (Algebra.regularDiscr k b)]

/-- **The trace form of a module twisted by an involution.** Let `b` be a basis of a simple
algebra `A` over an ordered field `k`, indexed by a type with `m = dim_k A` elements, and let `σ`
be a `k`-linear involution of `A`, not necessarily an anti-automorphism. For every `A`-module `M`,
`m ^ m · |det (tr(b i * σ (b j) | M))| = (dim_k M) ^ m · |disc(b)|`, where `disc(b)` is the
regular discriminant of `b`. -/
theorem card_pow_mul_abs_det_trace_lsmul_mul [LinearOrder k] [IsStrictOrderedRing k]
    (b : Basis ι k A) {σ : A →ₗ[k] A} (hσ : Function.Involutive σ) :
    (Fintype.card ι : k) ^ Fintype.card ι *
        |(Matrix.of fun i j ↦ trace k M (Algebra.lsmul k k M (b i * σ (b j)))).det| =
      (finrank k M : k) ^ Fintype.card ι * |Algebra.regularDiscr k b| := by
  have hdet : |LinearMap.det σ| = 1 := by
    have h : LinearMap.det σ ^ 2 = 1 := by
      have hσσ : σ ∘ₗ σ = LinearMap.id := LinearMap.ext fun x ↦ hσ x
      rw [sq, ← LinearMap.det_comp, hσσ, LinearMap.det_id]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs, h])
  have h := congrArg abs (card_pow_mul_det_trace_lsmul_mul M b σ)
  simpa [abs_mul, abs_pow, hdet] using h

end Discriminant

end IsSimpleRing
