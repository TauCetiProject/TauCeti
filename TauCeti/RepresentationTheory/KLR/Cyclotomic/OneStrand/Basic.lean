/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Basic
public import TauCeti.RepresentationTheory.KLR.OneStrand
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Cyclotomic quiver Hecke algebras on one strand

On one strand, the cyclotomic quiver Hecke algebra of weight `Λ` is the product of the
truncated polynomial rings `k[X] ⧸ (X ^ Λ c)` over all colours `c`. The idempotent `e(i)` goes
to the indicator of the colour of `i`, and the dot goes to the class of `X` in every factor.
`oneStrandContentEquiv` identifies the block of a single colour `c` with `k[y] ⧸ (y ^ Λ c)`.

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

variable (c : I)

local notation "blockIdem" =>
  isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := 1) (Λ := Λ) (Finsupp.single c 1)

private theorem oneStrandEquiv_corner_val_of_ne {j : I} (hj : j ≠ c)
    (z : (blockIdem).Corner) :
    oneStrandEquiv P Λ z.val j = 0 := by
  have hz := congrArg (fun a ↦ oneStrandEquiv P Λ a j) ((blockIdem).mul_corner_val z)
  simpa [map_mul, hj] using hz.symm

/-- Evaluation at the colour of a one-strand block identifies it with its truncated
polynomial factor. -/
def oneStrandContentEquiv :
    (blockIdem).Corner ≃ₐ[k] k[X] ⧸ Ideal.span {(X ^ Λ c : k[X])} := by
  let f := (Pi.evalAlgHom k (fun i ↦ k[X] ⧸ Ideal.span {(X ^ Λ i : k[X])}) c).comp
    (oneStrandEquiv P Λ).toAlgHom
  have hf : f (mkAlgHom (contentIdempotent (n := 1) (Finsupp.single c 1))) = 1 := by
    simp [f]
  let g := (blockIdem).restrictCorner f hf
  have hbij : Function.Bijective g := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply (oneStrandEquiv P Λ).injective
      funext j
      by_cases hj : j = c
      · subst j
        simpa [g, f] using hxy
      · rw [oneStrandEquiv_corner_val_of_ne P Λ c hj x,
          oneStrandEquiv_corner_val_of_ne P Λ c hj y]
    · intro p
      let z := (oneStrandEquiv P Λ).symm (Pi.single c p)
      refine ⟨(blockIdem).compressAlgHom k (isMulCentral_mkAlgHom_contentIdempotent _) z, ?_⟩
      dsimp only [g]
      rw [(blockIdem).compressAlgHom_apply, (blockIdem).restrictCorner_compress]
      simp [f, z]
  exact AlgEquiv.ofBijective g hbij

/-- On a block element the one-strand identification evaluates the corresponding component of
the one-strand polynomial product. -/
@[simp]
theorem oneStrandContentEquiv_apply (x : (blockIdem).Corner) :
    oneStrandContentEquiv P Λ c x = oneStrandEquiv P Λ x.val c := by
  unfold oneStrandContentEquiv
  exact (AlgEquiv.ofBijective_apply _ _ _).trans (IsIdempotentElem.restrictCorner_apply _ _ _ _)

/-- The inverse one-strand identification embeds the truncated polynomial in its colour
component of the product. -/
@[simp]
theorem oneStrandEquiv_val_oneStrandContentEquiv_symm
    (p : k[X] ⧸ Ideal.span {(X ^ Λ c : k[X])}) :
    oneStrandEquiv P Λ ((oneStrandContentEquiv P Λ c).symm p).val = Pi.single c p := by
  let z := (oneStrandContentEquiv P Λ c).symm p
  funext j
  by_cases hj : j = c
  · subst j
    rw [Pi.single_eq_same, ← oneStrandContentEquiv_apply, AlgEquiv.apply_symm_apply]
  · rw [oneStrandEquiv_corner_val_of_ne P Λ c hj z, Pi.single_eq_of_ne hj]

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
