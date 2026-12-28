/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.RingTheory.Kaehler.Diagonal
public import TauCeti.RingTheory.MvPolynomial.Triangular

/-!
# The diagonal of a polynomial algebra

Let `P = MvPolynomial σ R` be a polynomial algebra over a commutative ring `R`. The elements

`tᵢ = Xᵢ ⊗ 1 - 1 ⊗ op Xᵢ`

of its enveloping algebra `P ⊗[R] Pᵐᵒᵖ` generate the kernel of the multiplication map
`P ⊗[R] Pᵐᵒᵖ → P`, `a ⊗ op b ↦ a b` (`MvPolynomial.ker_lmulOp_eq_span`), and any finite list of
distinct ones is a weakly regular sequence
(`MvPolynomial.isWeaklyRegular_map_X_tmul_one_sub_one_tmul_op_X`). For finitely many variables this
presents `P` as the quotient of its enveloping algebra by a weakly regular sequence, the input for
the Koszul resolution of `P` as a bimodule. No hypothesis on `R` is needed; `R` may be zero, which
is why the sequence is only said to be weakly regular.

The same statements are proved for `P ⊗[R] P` and the elements `Xᵢ ⊗ 1 - 1 ⊗ Xᵢ`, from which those
for the enveloping algebra follow. There `P ⊗[R] P` is the polynomial algebra on two copies of
`σ`, and the elements are the differences of corresponding variables.

A homomorphism `f : R → R'` of ground rings induces a homomorphism of enveloping algebras
`MvPolynomial.mapEnveloping σ f`, compatible with the multiplication maps
(`MvPolynomial.lmulOp_mapEnveloping`).

## Main definitions

* `MvPolynomial.mapEnveloping`: the map of enveloping algebras induced by a map of ground rings.

## Main results

* `MvPolynomial.kaehlerDifferential_ideal_eq_span`: the elements `Xᵢ ⊗ 1 - 1 ⊗ Xᵢ` generate the
  kernel of `P ⊗[R] P → P`.
* `MvPolynomial.isWeaklyRegular_map_X_tmul_one_sub_one_tmul_X`,
  `MvPolynomial.isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_X`: they are weakly regular.
* `MvPolynomial.ker_lmulOp_eq_span`,
  `MvPolynomial.isWeaklyRegular_map_X_tmul_one_sub_one_tmul_op_X`,
  `MvPolynomial.isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X`: the same for the enveloping
  algebra.

## References

* J.-L. Loday, *Cyclic Homology*, §3.2.
-/

public section

open MulOpposite RingTheory.Sequence TensorProduct

namespace MvPolynomial

variable (σ R : Type*) [CommRing R]

/-- The elements `Xᵢ ⊗ₜ 1 - 1 ⊗ₜ Xᵢ` generate the kernel of the multiplication map
`P ⊗[R] P → P` of the polynomial algebra `P = MvPolynomial σ R`. -/
theorem kaehlerDifferential_ideal_eq_span :
    KaehlerDifferential.ideal R (MvPolynomial σ R) =
      Ideal.span (Set.range fun i : σ ↦
        (X i ⊗ₜ[R] 1 - 1 ⊗ₜ[R] X i : MvPolynomial σ R ⊗[R] MvPolynomial σ R)) := by
  rw [KaehlerDifferential.ideal_eq_span_of_adjoin_eq_top adjoin_range_X, ← Set.range_comp]
  rfl

/-- The elements `Xᵢ ⊗ₜ 1 - 1 ⊗ₜ op Xᵢ` generate the kernel of the multiplication map
`P ⊗[R] Pᵐᵒᵖ → P` of the polynomial algebra `P = MvPolynomial σ R`. -/
theorem ker_lmulOp_eq_span :
    RingHom.ker (Algebra.TensorProduct.lmulOp R (MvPolynomial σ R) :
        MvPolynomial σ R ⊗[R] (MvPolynomial σ R)ᵐᵒᵖ →+* MvPolynomial σ R) =
      Ideal.span (Set.range fun i : σ ↦
        (X i ⊗ₜ[R] 1 - 1 ⊗ₜ[R] op (X i) :
          MvPolynomial σ R ⊗[R] (MvPolynomial σ R)ᵐᵒᵖ)) := by
  rw [Algebra.TensorProduct.ker_lmulOp_eq_span_of_adjoin_eq_top adjoin_range_X, ← Set.range_comp]
  rfl

variable {σ}

/-- For distinct variables, the elements `Xᵢ ⊗ₜ 1 - 1 ⊗ₜ Xᵢ` form a weakly regular sequence in
`P ⊗[R] P`, for the polynomial algebra `P = MvPolynomial σ R` over any commutative ring `R`. -/
theorem isWeaklyRegular_map_X_tmul_one_sub_one_tmul_X (l : List σ) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial σ R ⊗[R] MvPolynomial σ R)
      (l.map fun i ↦ (X i ⊗ₜ[R] 1 - 1 ⊗ₜ[R] X i :
        MvPolynomial σ R ⊗[R] MvPolynomial σ R)) := by
  have hl' (i : σ) : (tensorEquivSum R σ σ R).symm (X (.inl i)) = X i ⊗ₜ[R] 1 := by
    rw [AlgEquiv.symm_apply_eq, tensorEquivSum_X_tmul_one]
  have hr (i : σ) : (tensorEquivSum R σ σ R).symm (X (.inr i)) = 1 ⊗ₜ[R] X i := by
    rw [AlgEquiv.symm_apply_eq, tensorEquivSum_one_tmul_X]
  have h := isWeaklyRegular_map_X_inl_sub_X_inr_of_flat
    (φ := (tensorEquivSum R σ σ R).symm.toRingEquiv.toRingHom)
    (.of_bijective (tensorEquivSum R σ σ R).symm.bijective) l hl
  simpa [hl', hr] using h

/-- For distinct variables, the elements `Xᵢ ⊗ₜ 1 - 1 ⊗ₜ op Xᵢ` form a weakly regular sequence in
the enveloping algebra `P ⊗[R] Pᵐᵒᵖ` of the polynomial algebra `P = MvPolynomial σ R` over any
commutative ring `R`. -/
theorem isWeaklyRegular_map_X_tmul_one_sub_one_tmul_op_X (l : List σ) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial σ R ⊗[R] (MvPolynomial σ R)ᵐᵒᵖ)
      (l.map fun i ↦ (X i ⊗ₜ[R] 1 - 1 ⊗ₜ[R] op (X i) :
        MvPolynomial σ R ⊗[R] (MvPolynomial σ R)ᵐᵒᵖ)) := by
  let e : MvPolynomial σ R ⊗[R] MvPolynomial σ R ≃ₐ[R]
      MvPolynomial σ R ⊗[R] (MvPolynomial σ R)ᵐᵒᵖ :=
    Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.toOpposite R _)
  refine (e.toRingEquiv.toAddEquiv.isWeaklyRegular_congr <| ?_).mp
    (isWeaklyRegular_map_X_tmul_one_sub_one_tmul_X R l hl)
  refine List.forall₂_map_left_iff.mpr <| List.forall₂_map_right_iff.mpr <|
    List.forall₂_same.mpr fun i _ x ↦ ?_
  simp [e, smul_eq_mul, map_mul, map_sub]

/-- The elements `X₁ ⊗ₜ 1 - 1 ⊗ₜ X₁, …, Xₘ ⊗ₜ 1 - 1 ⊗ₜ Xₘ` form a weakly regular sequence in
`P ⊗[R] P`, for the polynomial algebra `P = MvPolynomial (Fin m) R`. -/
theorem isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_X (m : ℕ) :
    IsWeaklyRegular (MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R)
      (List.ofFn fun i : Fin m ↦ (X i ⊗ₜ[R] 1 - 1 ⊗ₜ[R] X i :
        MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R)) := by
  rw [List.ofFn_eq_map]
  exact isWeaklyRegular_map_X_tmul_one_sub_one_tmul_X R _ (List.nodup_finRange m)

/-- The elements `X₁ ⊗ₜ 1 - 1 ⊗ₜ op X₁, …, Xₘ ⊗ₜ 1 - 1 ⊗ₜ op Xₘ` form a weakly regular sequence in
the enveloping algebra `P ⊗[R] Pᵐᵒᵖ` of the polynomial algebra `P = MvPolynomial (Fin m) R`. -/
theorem isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X (m : ℕ) :
    IsWeaklyRegular (MvPolynomial (Fin m) R ⊗[R] (MvPolynomial (Fin m) R)ᵐᵒᵖ)
      (List.ofFn fun i : Fin m ↦ (X i ⊗ₜ[R] 1 - 1 ⊗ₜ[R] op (X i) :
        MvPolynomial (Fin m) R ⊗[R] (MvPolynomial (Fin m) R)ᵐᵒᵖ)) := by
  rw [List.ofFn_eq_map]
  exact isWeaklyRegular_map_X_tmul_one_sub_one_tmul_op_X R _ (List.nodup_finRange m)

section MapEnveloping

variable (σ) {R} {R' : Type*} [CommRing R'] (f : R →+* R')

/-- The homomorphism of enveloping algebras of polynomial algebras induced by a homomorphism `f` of
ground rings, `p ⊗ op q ↦ f(p) ⊗ op f(q)`. -/
noncomputable def mapEnveloping : MvPolynomial σ R ⊗[R] (MvPolynomial σ R)ᵐᵒᵖ →+*
    MvPolynomial σ R' ⊗[R'] (MvPolynomial σ R')ᵐᵒᵖ :=
  Algebra.TensorProduct.mapRingHom f (map f) (RingHom.op (map f))
    (RingHom.ext fun r ↦ by simp [algebraMap_eq])
    (RingHom.ext fun r ↦ by simp [algebraMap_eq, MulOpposite.algebraMap_apply])

/-- `mapEnveloping` on a pure tensor. -/
@[simp]
theorem mapEnveloping_tmul (p : MvPolynomial σ R) (q : (MvPolynomial σ R)ᵐᵒᵖ) :
    mapEnveloping σ f (p ⊗ₜ q) = map f p ⊗ₜ op (map f q.unop) :=
  Algebra.TensorProduct.mapRingHom_tmul ..

/-- The multiplication of the enveloping algebra is natural in the ground ring. -/
@[simp]
theorem lmulOp_mapEnveloping (x : MvPolynomial σ R ⊗[R] (MvPolynomial σ R)ᵐᵒᵖ) :
    Algebra.TensorProduct.lmulOp R' _ (mapEnveloping σ f x) =
      map f (Algebra.TensorProduct.lmulOp R _ x) := by
  induction x with
  | tmul p q => simp
  | add x y hx hy => simp [hx, hy]

end MapEnveloping

end MvPolynomial
