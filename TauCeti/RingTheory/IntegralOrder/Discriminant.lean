/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Discriminant.Opposite
public import TauCeti.RingTheory.IntegralOrder.Basic
import TauCeti.RingTheory.Semisimple.Trace.Isotypic

/-!
# Regular discriminants of orders

An order over a fraction ring and its opposite have the same regular discriminant when the
ambient regular trace form is nondegenerate (`TauCeti.IntegralOrder.IsOrder.regularDiscr_op`).
This applies to orders in finite-dimensional division `ℚ`-algebras, as used for the right
class-index bound in Masser and Wüstholz, *Factorization estimates for abelian varieties*, §3,
last paragraph.

In a basis `c` of the ambient algebra, the discriminant of an order with basis `b` is
`det_c(b) ^ 2 * disc(c)` (`TauCeti.IntegralOrder.IsOrder.algebraMap_regularDiscr_eq_det_sq_mul`).

For an `R`-order `Λ` in a simple algebra `E` over the ordered fraction field `K` of `R`, with an
`R`-basis `b` of `m` elements, a `K`-linear involution `σ` of `E` and an `E`-module `V`,

`m ^ m · |det (tr(b i * σ (b j) | V))| = (dim_K V) ^ m · |disc(Λ)|`

(`TauCeti.IntegralOrder.IsOrder.card_pow_mul_abs_det_trace_lsmul_mul`), where `disc(Λ)` is the
regular discriminant of `b` over `R`. This is the order form of
`IsSimpleRing.card_pow_mul_abs_det_trace_lsmul_mul`, the comparison in Masser and Wüstholz, §5,
Lemma 5.2, between the regular discriminant of an endomorphism order and the Gram determinant of
its Rosati trace form.
-/

public section

open Module Submodule MulOpposite

namespace TauCeti.IntegralOrder.IsOrder

variable {R K E ι : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
  {Λ : Subalgebra R E} [Fintype ι] [DecidableEq ι]

/-- When the ambient regular trace form is nondegenerate, an order and its opposite have the
same regular discriminant for corresponding bases. -/
theorem regularDiscr_op (hΛ : IsOrder K Λ)
    (hB : (Algebra.regularTraceForm K E).Nondegenerate) (b : Basis ι R Λ) :
    Algebra.regularDiscr R (b.map Λ.linearEquivOp) = Algebra.regularDiscr R b := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hspan : span K (Set.range Λ.val) = ⊤ := by simpa using hΛ.span_eq_top
  let bK := hΛ.ambientBasis b
  have := Module.Finite.of_basis bK
  let bop := b.map Λ.linearEquivOp
  have := Module.Free.of_basis bop
  have := Module.Finite.of_basis bop
  have hΛop := isOrder_op_iff.mpr hΛ
  have hspanop : span K (Set.range Λ.op.val) = ⊤ := by
    rw [Subalgebra.coe_val, Subtype.range_val]
    exact hΛop.span_eq_top
  apply IsFractionRing.injective R K
  rw [Algebra.algebraMap_regularDiscr Λ.op.val Subtype.val_injective hspanop,
    Algebra.algebraMap_regularDiscr Λ.val Subtype.val_injective hspan]
  have heq : Λ.op.val ∘ (b.map Λ.linearEquivOp) = op ∘ (Λ.val ∘ b) := by
    funext i
    simp only [Function.comp_apply, Basis.map_apply, Subalgebra.val_apply,
      Subalgebra.linearEquivOp_apply_coe]
  rw [heq, Algebra.regularDiscr_op hB]

/-- **The discriminant of an order in a rational basis.** For an `R`-basis `b` of an order `Λ` and
any `K`-basis `c` of `E`, the image of the regular discriminant of `b` is
`det_c(b) ^ 2 * disc(c)`, where `b` is read as a `K`-basis of `E` (`IsOrder.ambientBasis`). -/
theorem algebraMap_regularDiscr_eq_det_sq_mul (hΛ : IsOrder K Λ) (b : Basis ι R Λ)
    (c : Basis ι K E) :
    algebraMap R K (Algebra.regularDiscr R b) =
      c.det (hΛ.ambientBasis b) ^ 2 * Algebra.regularDiscr K c := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hspan : span K (Set.range Λ.val) = ⊤ := by simpa using hΛ.span_eq_top
  rw [Algebra.algebraMap_regularDiscr Λ.val Subtype.val_injective hspan b,
    show Λ.val ∘ b = hΛ.ambientBasis b from funext fun i => (hΛ.ambientBasis_apply b i).symm,
    Algebra.regularDiscr_eq_det_toMatrix_sq_mul c, ← Basis.det_apply]

section Trace

variable [LinearOrder K] [IsStrictOrderedRing K] [IsSimpleRing E]
variable (V : Type*) [AddCommGroup V] [Module K V] [Module E V] [IsScalarTower K E V]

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
          LinearMap.trace K V (Algebra.lsmul K K V ((b i : E) * σ (b j)))).det| =
      (finrank K V : K) ^ Fintype.card ι * |algebraMap R K (Algebra.regularDiscr R b)| := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hspan : span K (Set.range Λ.val) = ⊤ := by simpa using hΛ.span_eq_top
  let bK := hΛ.ambientBasis b
  have hb : ∀ i, bK i = b i := hΛ.ambientBasis_apply b
  have hbK : (Λ.val ∘ b : ι → E) = bK := funext fun i ↦ (hb i).symm
  rw [Algebra.algebraMap_regularDiscr Λ.val Subtype.val_injective hspan, hbK,
    ← IsSimpleRing.card_pow_mul_abs_det_trace_lsmul_mul V bK hσ]
  simp only [hb]

end Trace

end TauCeti.IntegralOrder.IsOrder
