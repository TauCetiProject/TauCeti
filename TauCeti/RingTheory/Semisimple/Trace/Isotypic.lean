/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import TauCeti.RingTheory.Discriminant.Regular
public import TauCeti.RingTheory.IntegralOrder.Basic
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Pi
import TauCeti.RingTheory.Localization.Module.Basis

/-!
# Traces on modules over a simple algebra

Let `A` be an algebra over a field `k`. Two semisimple `A`-modules `M` and `N` which are isotypic
of the same type `S`, that is, direct sums of copies of one module `S`, have proportional traces:

`dim_k N • tr(a | M) = dim_k M • tr(a | N)`

for every `a : A` (`IsIsotypicOfType.finrank_nsmul_trace_lsmul_eq`). Indeed, if `M ≅ Sⁿ` then
`tr(a | M) = n • tr(a | S)` and `dim_k M = n • dim_k S`.

Over a simple ring `A` every module is isotypic of the type of a minimal left ideal, the regular
module `A` included. So every `A`-module `M` has trace proportional to the regular trace:

`dim_k A • tr(a | M) = dim_k M • tr_k(L_a)`

(`IsSimpleRing.finrank_nsmul_trace_lsmul_eq`), where `L_a` is left multiplication by `a` on `A`.
No finiteness is assumed: if `A` or `M` is not finite-dimensional, both sides vanish. A single
proportionality of this kind fails for semisimple algebras which are not simple, such as `k × k`
acting on `k` through the first factor.

The second half of the file takes Gram determinants. For a basis `b` of `A`, indexed by a type
with `m` elements, and a `k`-linear map `σ : A → A`, the trace form of `M` twisted by `σ` has

`m ^ m · det (tr(b i * σ (b j) | M)) = (dim_k M) ^ m · det σ · disc(b)`

(`IsSimpleRing.card_pow_mul_det_trace_lsmul_mul`), where `disc(b)` is the regular discriminant
`Algebra.regularDiscr k b`. When `σ` is an involution, `det σ = ±1`, so over an ordered field

`m ^ m · |det (tr(b i * σ (b j) | M))| = (dim_k M) ^ m · |disc(b)|`

(`IsSimpleRing.card_pow_mul_abs_det_trace_lsmul_mul`). The involution need not be an algebra
anti-automorphism, nor preserve any lattice. For an `R`-order `Λ` in a simple algebra over the
fraction field of `R`, with an `R`-basis `b`, the same identity holds with the regular
discriminant of `Λ` over `R` (`TauCeti.IntegralOrder.IsOrder.card_pow_mul_abs_det_trace_lsmul_mul`).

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
* `TauCeti.IntegralOrder.IsOrder.card_pow_mul_abs_det_trace_lsmul_mul`: the same for a basis of an
  order.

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

/-- On a module isomorphic to `Sⁿ`, the trace of `a` is `n` times its trace on `S`, and the
dimension is `n` times that of `S`. No finiteness is needed: if `S` is not finite-dimensional, all
four quantities vanish unless `n = 0`, and then the module is trivial. -/
private theorem trace_lsmul_eq_nsmul_and_finrank_eq_mul {S : Type*} [AddCommGroup S] [Module k S]
    [Module A S] [IsScalarTower k A S] {n : ℕ} (e : M ≃ₗ[A] (Fin n → S))
    (a : A) :
    trace k M (Algebra.lsmul k k M a) = n • trace k S (Algebra.lsmul k k S a) ∧
      finrank k M = n * finrank k S := by
  by_cases hS : Module.Finite k S
  · refine ⟨?_, ?_⟩
    · rw [← trace_conj' _ (e.restrictScalars k), e.conj_lsmul_eq_piMap, trace_piMap,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    · rw [(e.restrictScalars k).finrank_eq, finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `M ≃ Fin 0 → S` is trivial, so its trace and dimension vanish.
    have : Subsingleton M := e.toEquiv.subsingleton
    rw [Subsingleton.elim (Algebra.lsmul k k M a) 0, map_zero, finrank_zero_of_subsingleton,
      zero_smul, zero_mul]
    exact ⟨rfl, rfl⟩
  · -- `S` embeds in `M` as the first coordinate, so `M` is not finite-dimensional either.
    have hM : ¬Module.Finite k M := fun _ ↦ hS <| .of_injective
      ((e.symm.toLinearMap ∘ₗ LinearMap.single A (fun _ ↦ S) ⟨0, hn⟩).restrictScalars k)
      (e.symm.injective.comp fun _ _ h ↦ Pi.single_injective _ h)
    rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hM,
      TauCeti.LinearMap.trace_eq_zero_of_not_finite hS, finrank_of_not_finite hM,
      finrank_of_not_finite hS]
    simp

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
  obtain ⟨htM, hdM⟩ := trace_lsmul_eq_nsmul_and_finrank_eq_mul (k := k) eM a
  obtain ⟨htN, hdN⟩ := trace_lsmul_eq_nsmul_and_finrank_eq_mul (k := k) eN a
  rw [htM, htN, hdM, hdN, smul_smul, smul_smul]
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
  have : Algebra.lsmul k k A a = LinearMap.mulLeft k a := LinearMap.ext fun _ ↦ by simp
  rw [← this]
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
    have hl : Algebra.lmul k A (b i * σ (b j)) = LinearMap.mulLeft k (b i * σ (b j)) :=
      LinearMap.ext fun _ ↦ by simp [mul_assoc]
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply, BilinForm.toMatrix_apply,
      BilinForm.compRight_apply, Algebra.regularTraceForm_apply, hl, smul_eq_mul, smul_eq_mul, h]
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
  rwa [abs_mul, abs_mul, abs_mul, hdet, one_mul, abs_pow, abs_pow, Nat.abs_cast,
    Nat.abs_cast] at h

end Discriminant

end IsSimpleRing

namespace TauCeti.IntegralOrder.IsOrder

variable {R K E : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [LinearOrder K] [IsStrictOrderedRing K] [Ring E] [Algebra K E] [Algebra R E]
  [IsScalarTower R K E] [IsSimpleRing E] {Λ : Subalgebra R E}
variable (V : Type*) [AddCommGroup V] [Module K V] [Module E V] [IsScalarTower K E V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The trace form of a module twisted by an involution, on an order.** Let `Λ` be an `R`-order
in a simple algebra `E` over the fraction field `K` of `R`, where `K` is ordered, and let `b` be an
`R`-basis of `Λ` with `m` elements, so that `m = dim_K E`. For every `K`-linear involution `σ` of
`E`, which need not preserve `Λ`, and every `E`-module `V`,
`m ^ m · |det (tr(b i * σ (b j) | V))| = (dim_K V) ^ m · |disc(Λ)|`, where `disc(Λ)` is the regular
discriminant of `b` over `R`. -/
theorem card_pow_mul_abs_det_trace_lsmul_mul (hΛ : IsOrder K Λ) (b : Basis ι R Λ)
    {σ : E →ₗ[K] E} (hσ : Function.Involutive σ) :
    (Fintype.card ι : K) ^ Fintype.card ι *
        |(Matrix.of fun i j ↦
          trace K V (Algebra.lsmul K K V ((b i : E) * σ (b j)))).det| =
      (finrank K V : K) ^ Fintype.card ι * |algebraMap R K (Algebra.regularDiscr R b)| := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hspan : Submodule.span K (Set.range Λ.val) = ⊤ := by simpa using hΛ.span_eq_top
  let bK := b.ofFractionRingOfSpan Λ.val.toLinearMap Subtype.val_injective hspan
  have hb : ∀ i, bK i = b i := fun i ↦
    Module.Basis.ofFractionRingOfSpan_apply b _ _ hspan i
  have hbK : (Λ.val ∘ b : ι → E) = bK := funext fun i ↦ (hb i).symm
  rw [Algebra.algebraMap_regularDiscr Λ.val Subtype.val_injective hspan, hbK,
    ← IsSimpleRing.card_pow_mul_abs_det_trace_lsmul_mul V bK hσ]
  simp only [hb]

end TauCeti.IntegralOrder.IsOrder
