/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.CharpolyRev
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Comap
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Mul
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.RingTheory.PolynomialLaw.Determinant.Reconstruction
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Opposite and contragredient determinants

A determinant `D` on an `A`-algebra `R` takes values in the commutative ring `A`, so reversing the
order of products does not affect multiplicativity: `x ↦ D(x.unop)` is a determinant `D.op` of the
same dimension on the opposite algebra `Rᵐᵒᵖ`, after every scalar extension. Restricting `D.op`
along an anti-homomorphism `R' →ₐ[A] Rᵐᵒᵖ` gives a determinant on `R'`.

For a group `G`, the antipode of the group Hopf algebra `A[G]` is the `A`-linear anti-involution
`g ↦ g⁻¹`, and restricting `D.op` along it gives the *contragredient* (dual) determinant `D∨`,
with `D∨(g) = D(g⁻¹)`. It is the determinant of the dual representation: if `ρ'(g)` is the
transpose `ρ(g⁻¹)ᵀ` of `ρ(g)⁻¹` for every `g`, then `det ∘ ρ' = (det ∘ ρ)∨`. Duality is an
involution, commutes with direct sums, inverts characters, and twisting by `θ` becomes twisting
by `θ⁻¹`. At `g ∈ G` the characteristic polynomial of `D∨` is the normalized reciprocal
`Xᵈ χ(g, X⁻¹) / χ(g, 0)` of that of `D`: its roots are the inverses of the roots of `χ(g, X)`.

## Main declarations

* `TauCeti.Determinant.op`: the determinant `x ↦ D(x.unop)` on `Rᵐᵒᵖ`, with `op_apply`,
  `charCoeff_op`, `trace_op` and `charpoly_op`.
* `TauCeti.Determinant.dual`: the contragredient `D∨` of a determinant on `A[G]`, computed after
  scalar extension through the antipode (`dual_toFun`), with `dual_apply`, `charCoeff_dual`,
  `trace_dual` and `charpoly_dual`, and their values `dual_apply_of`, `charCoeff_dual_of` and
  `charpoly_dual_of` at `g ∈ G`.
* `TauCeti.Determinant.dual_dual`, `TauCeti.Determinant.dual_mul`,
  `TauCeti.Determinant.dual_twist`: duality is an involution, commutes with products and turns
  the twist by `θ` into the twist by `θ⁻¹`.
* `TauCeti.Determinant.algHomPow_lift_dual`: the dual of the `d`-th power of a character `χ` is
  the `d`-th power of `χ⁻¹`.
* `TauCeti.Determinant.C_eval_zero_mul_charpoly_dual_of`,
  `TauCeti.Determinant.charpoly_dual_of_eq_C_mul_reflect`: the characteristic polynomial of `D∨`
  at `g` is the normalized reciprocal of that of `D`.
* `TauCeti.Determinant.charpolyRev_dual_of`: the reverse characteristic polynomial `D∨(1 - X g)` is
  the normalized reflection of `D(1 - X g)`, with constant term `1`.
* `TauCeti.Determinant.algHomDet_eq_dual`, `TauCeti.Determinant.algHomDet_dual`: the
  determinant of the transpose-inverse representation is the dual of `det ∘ ρ`.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.5](https://arxiv.org/abs/0809.0415), for
  determinants on group algebras
* [J. Quast, *Deformations of G-valued pseudocharacters*, §3.4](https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf),
  for the dual of a pseudocharacter
-/

public section

noncomputable section

universe u

open TensorProduct Polynomial Matrix

namespace TauCeti

namespace Determinant

section Op

variable {A : Type u} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}
  (D : Determinant A R d)

/-- The determinant `x ↦ D(x.unop)` on the opposite algebra `Rᵐᵒᵖ`: the law of `D` composed with
the degree-one law of `unop`. It is multiplicative because `D` takes values in a commutative
ring. -/
def op : Determinant A Rᵐᵒᵖ d where
  toLaw :=
    D.toLaw.comp (MulOpposite.opLinearEquiv A : R ≃ₗ[A] Rᵐᵒᵖ).symm.toLinearMap.toPolynomialLaw
  isHomogeneousOfDegree := by
    simpa using D.isHomogeneousOfDegree.comp (LinearMap.isHomogeneousOfDegree_toPolynomialLaw _)
  isMultiplicative := by
    set u := (MulOpposite.opLinearEquiv A : R ≃ₗ[A] Rᵐᵒᵖ).symm.toLinearMap
    -- after scalar extension to a commutative `S`, `unop` still reverses products
    have hu {S : Type u} [CommSemiring S] [Algebra A S] (x y : S ⊗[A] Rᵐᵒᵖ) :
        u.baseChange S (x * y) = u.baseChange S y * u.baseChange S x := by
      induction x using TensorProduct.inductionOn with
      | tmul s r =>
        induction y using TensorProduct.inductionOn with
        | tmul t r' => simp [u, mul_comm s t]
        | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', add_mul]
      | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', mul_add]
    exact
      { toFun'_one S _ _ := by
          simp [u, Algebra.TensorProduct.one_def]
        toFun'_mul x y := by
          simp only [PolynomialLaw.comp_toFun', Function.comp_apply,
            LinearMap.toPolynomialLaw_toFun', hu, D.isMultiplicative.toFun'_mul, mul_comm] }

/-- The law of `D.op` is the law of `D` composed with the degree-one law of `unop`. -/
theorem toLaw_op :
    D.op.toLaw =
      D.toLaw.comp (MulOpposite.opLinearEquiv A : R ≃ₗ[A] Rᵐᵒᵖ).symm.toLinearMap.toPolynomialLaw :=
  (rfl)

/-- After scalar extension to `S`, the law of `D.op` is the law of `D` composed with `unop`
extended to `S`. -/
@[simp]
theorem op_toFun (S : Type*) [CommSemiring S] [Algebra A S] (x : S ⊗[A] Rᵐᵒᵖ) :
    D.op.toLaw.toFun S x =
      D.toLaw.toFun S
        ((MulOpposite.opLinearEquiv A : R ≃ₗ[A] Rᵐᵒᵖ).symm.toLinearMap.lTensor S x) := by
  rw [toLaw_op, PolynomialLaw.toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
    LinearMap.baseChange_eq_lTensor]

/-- The value of `D.op` at `x` is `D x.unop`. -/
@[simp]
theorem op_apply (x : Rᵐᵒᵖ) : D.op x = D x.unop := by
  simp [apply_eq_lid_toFun]

/-- The characteristic coefficients of `D.op` at `x` are those of `D` at `x.unop`. -/
@[simp]
theorem charCoeff_op (i : ℕ) (x : Rᵐᵒᵖ) : D.op.charCoeff i x = D.charCoeff i x.unop := by
  rcases lt_or_ge d i with hi | hi
  · rw [charCoeff_eq_zero _ hi, charCoeff_eq_zero _ hi]
  rw [← coeff_rid_toFun_one_tmul_add_X_tmul_one _ hi,
    ← coeff_rid_toFun_one_tmul_add_X_tmul_one _ hi, op_toFun]
  simp

/-- The trace of `D.op` at `x` is the trace of `D` at `x.unop`. -/
@[simp]
theorem trace_op (x : Rᵐᵒᵖ) : D.op.trace x = D.trace x.unop := by
  rw [trace_apply, trace_apply, charCoeff_op]

end Op

section OpCharpoly

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}
  (D : Determinant A R d)

/-- The characteristic polynomial of `D.op` at `x` is that of `D` at `x.unop`. -/
@[simp]
theorem charpoly_op (x : Rᵐᵒᵖ) : D.op.charpoly x = D.charpoly x.unop := by
  simp [charpoly_eq_sum]

end OpCharpoly

section Dual

variable {A : Type u} [CommSemiring A] {G : Type*} [Group G] {d : ℕ}
  (D : Determinant A (MonoidAlgebra A G) d)

/-- The contragredient `D∨` of a determinant on a group `G`: the restriction of `D.op` along the
antipode `g ↦ g⁻¹` of `A[G]`, an anti-homomorphism. Its value at `g` is `D(g⁻¹)`. -/
def dual : Determinant A (MonoidAlgebra A G) d :=
  D.op.comap (HopfAlgebra.antipodeAlgHomOp A (MonoidAlgebra A G))

/-- The dual is the restriction of `D.op` along the antipode of `A[G]`. -/
theorem dual_eq_comap :
    D.dual = D.op.comap (HopfAlgebra.antipodeAlgHomOp A (MonoidAlgebra A G)) :=
  (rfl)

/-- After scalar extension to `S`, the law of `D∨` is the law of `D` composed with the antipode
`g ↦ g⁻¹` extended to `S`. -/
@[simp]
theorem dual_toFun (S : Type*) [CommSemiring S] [Algebra A S] (x : S ⊗[A] MonoidAlgebra A G) :
    D.dual.toLaw.toFun S x =
      D.toLaw.toFun S ((HopfAlgebra.antipode A : MonoidAlgebra A G →ₗ[A] _).lTensor S x) := by
  have h : (MulOpposite.opLinearEquiv A : MonoidAlgebra A G ≃ₗ[A] _).symm.toLinearMap ∘ₗ
      (HopfAlgebra.antipodeAlgHomOp A (MonoidAlgebra A G)).toLinearMap =
        HopfAlgebra.antipode A := by
    ext; simp
  rw [dual, comap_toFun, op_toFun, ← AlgHom.lTensor_toLinearMap_apply,
    ← LinearMap.lTensor_comp_apply, h]

/-- The value of `D∨` at `x` is the value of `D` at the antipode of `x`. -/
@[simp]
theorem dual_apply (x : MonoidAlgebra A G) : D.dual x = D (HopfAlgebra.antipode A x) := by
  rw [apply_eq_lid_toFun, dual_toFun, LinearMap.lTensor_tmul, apply_eq_lid_toFun]

/-- The value of `D∨` at `g ∈ G` is `D(g⁻¹)`. -/
theorem dual_apply_of (g : G) :
    D.dual (MonoidAlgebra.of A G g) = D (MonoidAlgebra.of A G g⁻¹) := by
  simp

/-- The characteristic coefficients of `D∨` at `x` are those of `D` at the antipode of `x`. -/
@[simp]
theorem charCoeff_dual (i : ℕ) (x : MonoidAlgebra A G) :
    D.dual.charCoeff i x = D.charCoeff i (HopfAlgebra.antipode A x) := by
  rw [dual, charCoeff_comap, charCoeff_op, HopfAlgebra.antipodeAlgHomOp_apply,
    MulOpposite.unop_op]

/-- The characteristic coefficients of `D∨` at `g ∈ G` are those of `D` at `g⁻¹`. -/
theorem charCoeff_dual_of (i : ℕ) (g : G) :
    D.dual.charCoeff i (MonoidAlgebra.of A G g) = D.charCoeff i (MonoidAlgebra.of A G g⁻¹) := by
  simp

/-- The trace of `D∨` at `x` is the trace of `D` at the antipode of `x`. -/
@[simp]
theorem trace_dual (x : MonoidAlgebra A G) :
    D.dual.trace x = D.trace (HopfAlgebra.antipode A x) := by
  rw [trace_apply, trace_apply, charCoeff_dual]

/-- Duality is an involution: `(D∨)∨ = D`, since `A[G]` is cocommutative, so its antipode is
an involution. -/
@[simp]
theorem dual_dual : D.dual.dual = D := by
  have h : (HopfAlgebra.antipode A : MonoidAlgebra A G →ₗ[A] _) ∘ₗ HopfAlgebra.antipode A =
      LinearMap.id :=
    LinearMap.ext fun x ↦ HopfAlgebra.antipode_antipode_of_isCocomm (R := A) x
  ext S _ _ x
  simp [PolynomialLaw.toFun'_eq_toFun, ← LinearMap.lTensor_comp_apply, h]

/-- Duality commutes with direct sums: `(D₁ D₂)∨ = D₁∨ D₂∨`. -/
@[simp]
theorem dual_mul {d₁ d₂ : ℕ} (D₁ : Determinant A (MonoidAlgebra A G) d₁)
    (D₂ : Determinant A (MonoidAlgebra A G) d₂) : (D₁.mul D₂).dual = D₁.dual.mul D₂.dual := by
  ext S _ _ x
  simp [toLaw_mul, PolynomialLaw.mul_toFun', PolynomialLaw.toFun'_eq_toFun]

/-- The dual of the twist by `θ` is the twist of the dual by `θ⁻¹`: `(D ⊗ θ)∨ = D∨ ⊗ θ⁻¹`. -/
@[simp]
theorem dual_twist (θ : G →* Aˣ) : (D.twist θ).dual = D.dual.twist θ⁻¹ := by
  -- twisting by `θ` after the antipode is the antipode after twisting by `θ⁻¹`
  have charTwist_comp_antipode :
      (MonoidAlgebra.charTwist θ : MonoidAlgebra A G →ₐ[A] _).toLinearMap ∘ₗ
          HopfAlgebra.antipode A =
        (HopfAlgebra.antipode A : MonoidAlgebra A G →ₗ[A] _) ∘ₗ
          (MonoidAlgebra.charTwist θ⁻¹ : MonoidAlgebra A G →ₐ[A] _).toLinearMap := by
    ext; simp [MonoidAlgebra.charTwist_single]
  ext S _ _ x
  simp only [PolynomialLaw.toFun'_eq_toFun, dual_toFun, twist_eq_comap, comap_toFun,
    ← AlgHom.lTensor_toLinearMap_apply, ← LinearMap.lTensor_comp_apply, charTwist_comp_antipode]

/-- The dual of the `d`-th power of a character `χ : G →* Aˣ`, viewed as an algebra map
`A[G] → A`, is the `d`-th power of `χ⁻¹`. -/
@[simp]
theorem algHomPow_lift_dual (χ : G →* Aˣ) :
    (algHomPow (MonoidAlgebra.lift A A G ((Units.coeHom A).comp χ)) d).dual =
      algHomPow (MonoidAlgebra.lift A A G ((Units.coeHom A).comp χ⁻¹)) d := by
  have h : (MonoidAlgebra.lift A A G ((Units.coeHom A).comp χ)).toLinearMap ∘ₗ
      HopfAlgebra.antipode A =
        (MonoidAlgebra.lift A A G ((Units.coeHom A).comp χ⁻¹)).toLinearMap := by
    ext; simp
  ext S _ _ x
  simp only [PolynomialLaw.toFun'_eq_toFun, dual_toFun, algHomPow_toFun,
    ← AlgHom.lTensor_toLinearMap_apply, ← LinearMap.lTensor_comp_apply, h]

end Dual

section DualCharpoly

variable {A : Type u} [CommRing A] {G : Type*} [Group G] {d : ℕ}
  (D : Determinant A (MonoidAlgebra A G) d)

/-- The characteristic polynomial of `D∨` at `x` is that of `D` at the antipode of `x`. -/
@[simp]
theorem charpoly_dual (x : MonoidAlgebra A G) :
    D.dual.charpoly x = D.charpoly (HopfAlgebra.antipode A x) := by
  simp [charpoly_eq_sum]

/-- The characteristic polynomial of `D∨` at `g ∈ G` is that of `D` at `g⁻¹`. -/
theorem charpoly_dual_of (g : G) :
    D.dual.charpoly (MonoidAlgebra.of A G g) = D.charpoly (MonoidAlgebra.of A G g⁻¹) := by
  simp

/-- **Reciprocal characteristic polynomial of the dual.** At `g ∈ G`,
`χ_D(g, 0) χ_{D∨}(g, X) = Xᵈ χ_D(g, X⁻¹)`, the reflection of `χ_D(g, X)` in degree `d`. -/
theorem C_eval_zero_mul_charpoly_dual_of (g : G) :
    C ((D.charpoly (MonoidAlgebra.of A G g)).eval 0) * D.dual.charpoly (MonoidAlgebra.of A G g) =
      (D.charpoly (MonoidAlgebra.of A G g)).reflect d := by
  simpa [charpoly_dual_of] using
    D.C_eval_zero_mul_charpoly_inv (Units.map (MonoidAlgebra.of A G) (toUnits g))

/-- **Reciprocal characteristic polynomial of the dual**, solved for `χ_{D∨}(g, X)`: it is
`χ_D(g, 0)⁻¹ Xᵈ χ_D(g, X⁻¹)`, where `χ_D(g, 0)⁻¹ = (-1)ᵈ D(g⁻¹)`. Its roots are the inverses of
those of `χ_D(g, X)`. -/
theorem charpoly_dual_of_eq_C_mul_reflect (g : G) :
    D.dual.charpoly (MonoidAlgebra.of A G g) =
      C ((-1) ^ d * D (MonoidAlgebra.of A G g⁻¹)) *
        (D.charpoly (MonoidAlgebra.of A G g)).reflect d := by
  simpa [charpoly_dual_of] using
    D.charpoly_inv (Units.map (MonoidAlgebra.of A G) (toUnits g))

/-- **Reverse characteristic polynomial of the dual.** At `g ∈ G`, `D∨(1 - X g)` is the
normalized reflection `(-1)ᵈ D(g)⁻¹ Xᵈ D(1 - X⁻¹ g)` of `D(1 - X g)`: the polynomial with constant
term `1` whose roots are the inverses of those of `D(1 - X g)`. -/
theorem charpolyRev_dual_of (g : G) :
    D.dual.charpolyRev (MonoidAlgebra.of A G g) =
      (D.charpolyRev (MonoidAlgebra.of A G g)).normalizedReflect d := by
  rw [(D.dual.charpolyRev_eq_iff_charpoly_eq D).2 (D.charpoly_dual_of g)]
  simpa using D.charpolyRev_inv (Units.map (MonoidAlgebra.of A G) (toUnits g))

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The determinant of the dual representation.** If `ρ'(g) = ρ(g⁻¹)ᵀ`, the transpose of
`ρ(g)⁻¹`, for every `g ∈ G`, then `det ∘ ρ'` is the dual of `det ∘ ρ`. -/
theorem algHomDet_eq_dual {ρ ρ' : MonoidAlgebra A G →ₐ[A] Matrix n n A}
    (h : ∀ g : G, ρ' (MonoidAlgebra.of A G g) = (ρ (MonoidAlgebra.of A G g⁻¹))ᵀ) :
    algHomDet ρ' = (algHomDet ρ).dual :=
  eq_of_charpoly_eq _ _ fun g ↦ by
    rw [charpoly_dual_of, charpoly_algHomDet, charpoly_algHomDet, h, Matrix.charpoly_transpose]

/-- **The determinant of the dual representation**, for the representation `g ↦ ρ(g⁻¹)ᵀ` built
from the antipode of `A[G]` and the transpose anti-isomorphism of matrices. -/
theorem algHomDet_dual (ρ : MonoidAlgebra A G →ₐ[A] Matrix n n A) :
    (algHomDet ρ).dual =
      algHomDet (((Matrix.transposeAlgEquiv n A A).symm : (Matrix n n A)ᵐᵒᵖ →ₐ[A] _).comp
        ((AlgHom.op ρ).comp (HopfAlgebra.antipodeAlgHomOp A (MonoidAlgebra A G)))) :=
  (algHomDet_eq_dual fun g ↦ by simp).symm

end DualCharpoly

end Determinant

end TauCeti
