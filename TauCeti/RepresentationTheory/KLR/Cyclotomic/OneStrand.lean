/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
public import TauCeti.RepresentationTheory.KLR.OneStrand
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Cyclotomic quiver Hecke algebras on one strand

On one strand, the cyclotomic quiver Hecke algebra of weight `Λ` is the product of the
truncated polynomial rings `k[X] ⧸ (X ^ Λ c)` over all colours `c`. The idempotent `e(i)` goes
to the indicator of the colour of `i`, and the dot goes to the class of `X` in every factor.
Thus the block of a single colour `c` is `k[y] ⧸ (y ^ Λ c)`.

The equivalence `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.oneStrandEquiv` is induced by
`TauCeti.KLR.QuiverHeckeAlgebra.oneStrandEquiv` and holds over every commutative ring and for
all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti.KLR

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- The product of the truncation maps `k[X] → k[X] ⧸ (X ^ Λ c)`. -/
private def truncate : (I → k[X]) →ₐ[k] Π c, k[X] ⧸ Ideal.span {(X ^ Λ c : k[X])} :=
  AlgHom.pi fun c => (Ideal.Quotient.mkₐ k _).comp (Pi.evalAlgHom k _ c)

omit [Fintype I] [DecidableEq I] in
private theorem truncate_apply (f : I → k[X]) (c : I) :
    truncate Λ f c = Ideal.Quotient.mk _ (f c) := (rfl)

private theorem truncate_oneStrandEquiv_y_pow_mul_e (r : Fin 1) (i : Fin 1 → I) :
    (truncate Λ).comp (oneStrandEquiv P).toAlgHom (y r) ^ Λ (i r) *
      (truncate Λ).comp (oneStrandEquiv P).toAlgHom (e i) = 0 := by
  rw [← map_pow, ← map_mul]
  ext c
  rw [AlgHom.comp_apply, truncate_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  simp only [AlgEquiv.toAlgHom_apply, map_mul, map_pow, oneStrandEquiv_y, oneStrandEquiv_e,
    Pi.mul_apply, Pi.pow_apply, Subsingleton.elim r 0]
  by_cases hc : c = i 0
  · subst hc
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · simp [hc]

/-- The one-strand cyclotomic map to the product of truncated polynomial rings. -/
private def toTruncated : CyclotomicQuiverHeckeAlgebra P 1 Λ →ₐ[k]
    Π c, k[X] ⧸ Ideal.span {(X ^ Λ c : k[X])} :=
  lift ((truncate Λ).comp (oneStrandEquiv P).toAlgHom)
    (fun r _ i => truncate_oneStrandEquiv_y_pow_mul_e P Λ r i)

private theorem toTruncated_mkAlgHom (a : QuiverHeckeAlgebra P 1) (c : I) :
    toTruncated P Λ (mkAlgHom a) c = Ideal.Quotient.mk _ (oneStrandEquiv P a c) := by
  simp [toTruncated, truncate_apply]

private theorem toTruncated_injective : Function.Injective (toTruncated P Λ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := mkAlgHom_surjective x
  rw [mkAlgHom_eq_zero_iff]
  have hdvd (c : I) : X ^ Λ c ∣ oneStrandEquiv P a c := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    simpa [toTruncated_mkAlgHom] using congrFun hx c
  choose h hh using hdvd
  rw [← (oneStrandEquiv P).symm_apply_apply a, oneStrandEquiv_symm_apply]
  refine sum_mem fun c _ => ?_
  rw [hh c, mul_comm, map_mul, map_pow, aeval_X, mul_assoc]
  exact (cyclotomicIdeal P 1 Λ).mul_mem_left _ _
    (y_pow_mul_e_mem_cyclotomicIdeal Λ 0 rfl (fun _ => c))

private theorem toTruncated_surjective : Function.Surjective (toTruncated P Λ) := by
  intro g
  choose f hf using fun c => Ideal.Quotient.mk_surjective (g c)
  exact ⟨mkAlgHom ((oneStrandEquiv P).symm f), funext fun c => by
    simp [toTruncated, truncate_apply, hf]⟩

/-- On one strand, the cyclotomic quiver Hecke algebra of weight `Λ` is the product of the
truncated polynomial rings `k[X] ⧸ (X ^ Λ c)` over all colours `c`. -/
def oneStrandEquiv : CyclotomicQuiverHeckeAlgebra P 1 Λ ≃ₐ[k]
    Π c, k[X] ⧸ Ideal.span {(X ^ Λ c : k[X])} :=
  AlgEquiv.ofBijective (toTruncated P Λ) ⟨toTruncated_injective P Λ, toTruncated_surjective P Λ⟩

@[simp]
theorem oneStrandEquiv_mkAlgHom (a : QuiverHeckeAlgebra P 1) (c : I) :
    oneStrandEquiv P Λ (mkAlgHom a) c =
      Ideal.Quotient.mk _ (QuiverHeckeAlgebra.oneStrandEquiv P a c) :=
  toTruncated_mkAlgHom P Λ a c

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
