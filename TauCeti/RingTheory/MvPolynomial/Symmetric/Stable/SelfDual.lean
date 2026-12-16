/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HopfAlgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
import TauCeti.RingTheory.MvPolynomial.Basic

/-!
# The symmetric functions as a self-dual Hopf algebra

The Hall inner product makes the Hopf algebra `Λ_R` of symmetric functions self-dual: the
comultiplication is adjoint to the multiplication, the counit to the unit and the antipode to
itself, that is, `⟨f g, h⟩ = ⟨f ⊗ g, Δ h⟩`, `⟨1, f⟩ = ε(f)` and `⟨S f, g⟩ = ⟨f, S g⟩`. On
`Λ_R ⊗ Λ_R` the form is the tensor square `⟨a ⊗ b, c ⊗ d⟩ = ⟨a, c⟩ ⟨b, d⟩` of the Hall inner
product, `LinearMap.BilinForm.tmul`.

The proof reads both sides as coefficients. For an exponent vector `a` on the alphabet `Fin d`
put `h_a = ∏ᵢ h_(aᵢ)`, a product of complete homogeneous symmetric functions. Pairing with `h_a`
reads off the coefficient of `x^a` in the specialization to `Fin d`
(`TauCeti.SymmetricFunction.hallInner_prod_of_stableHsymm`), because `h_a` is the product `h_μ`
over the partition `μ` of the exponents of `a`, and the `h_μ` are dual to the monomial symmetric
functions. In the same way, pairing an element of `Λ_R ⊗ Λ_R` with `h_a ⊗ h_b` reads off the
coefficient of `x^a y^b` in its specialization to the two alphabets `Fin d` and `Fin e`. The
comultiplication splits the alphabet (`TauCeti.SymmetricFunction.splitSpecialization_comul`).
So for the element `Δ x` this is the coefficient, in the specialization of `x` to `Fin (d + e)`,
of the monomial whose exponent vector is `a` followed by `b`, which is `⟨h_a h_b, x⟩`. The `h_a`
contain the basis `(h_μ)`, which gives the identity for all `f` and `g`. The case of the empty
alphabet is `⟨1, x⟩ = ε(x)`.

The antipode is `S f = (-1)^n ω f` in degree `n` (`TauCeti.SymmetricFunction.antipode_of`), and
`ω` is an isometry preserving degrees, so `S` is self-adjoint.

## Main results

* `TauCeti.SymmetricFunction.hallInner_one_left`, `TauCeti.SymmetricFunction.hallInner_one_right`:
  `⟨1, x⟩ = ⟨x, 1⟩ = ε(x)`.
* `TauCeti.SymmetricFunction.tmul_hallInner_prod_of_stableHsymm_tmul`: pairing with
  `h_a ⊗ h_b` reads off the coefficient of `x^a y^b` in the split specialization.
* `TauCeti.SymmetricFunction.hallInner_mul`: `⟨f g, h⟩ = ⟨f ⊗ g, Δ h⟩`.
* `TauCeti.SymmetricFunction.hallInner_antipode`: `⟨S f, g⟩ = ⟨f, S g⟩`.
* `TauCeti.SymmetricFunction.tmul_hallInner_comm`,
  `TauCeti.SymmetricFunction.tmul_hallInner_map_omega`: the swap of the tensor factors and `id ⊗ ω`
  are self-adjoint for the tensor square of the Hall inner product.
* `TauCeti.SymmetricFunction.tensorProduct_schurBasis_repr`: the coordinates of `Λ_R ⊗ Λ_R` in the
  basis `(s_α ⊗ s_β)` are the pairings with `s_α ⊗ s_β`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Example 25: the Hopf algebra `Λ` is self-dual for the Hall inner product.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, Section 2.5: the self-duality of `Λ`
  for the Hall inner product.
-/

public section

open DirectSum MvPolynomial TensorProduct

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ}

namespace SymmetricFunction

/-- **The unit is adjoint to the counit**: `⟨1, x⟩ = ε(x)`. It is the coefficient of the empty
monomial in the specialization to the empty alphabet. -/
@[simp]
theorem hallInner_one_left (x : SymmetricFunction R) :
    hallInner R 1 x = Coalgebra.counit (R := R) x := by
  have h := hallInner_prod_of_stableHsymm (0 : Fin 0 →₀ ℕ) x
  rw [Finset.univ_eq_empty, Finset.prod_empty] at h
  rw [h, ← C_counit, coeff_zero_C]

/-- **The unit is adjoint to the counit**, on the right: `⟨x, 1⟩ = ε(x)`. -/
@[simp]
theorem hallInner_one_right (x : SymmetricFunction R) :
    hallInner R x 1 = Coalgebra.counit (R := R) x := by
  rw [hallInner_comm, hallInner_one_left]

/-- **Pairing with `h_a ⊗ h_b` reads off a coefficient of the split specialization**: for exponent
vectors `a` on `Fin d` and `b` on `Fin e`, the pairing of `∏ᵢ h_(aᵢ) ⊗ ∏ⱼ h_(bⱼ)` with an element
of `Λ_R ⊗ Λ_R` is the coefficient of `x^a y^b` in its specialization to the alphabets `Fin d` and
`Fin e`. -/
theorem tmul_hallInner_prod_of_stableHsymm_tmul {d e : ℕ} (a : Fin d →₀ ℕ) (b : Fin e →₀ ℕ)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R)
        ((∏ i, of _ (a i) (stableHsymm R (a i))) ⊗ₜ ∏ j, of _ (b j) (stableHsymm R (b j))) t =
      (splitSpecialization R d e t).coeff (a.sumElim b) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp [hallInner_prod_of_stableHsymm, coeff_sumElim_rename_inl_mul_rename_inr, mul_comm]
  | add t t' ht ht' =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ht, ht']

/-- `⟨h_a h_b, x⟩ = ⟨h_a ⊗ h_b, Δ x⟩`: both sides are the coefficient of `x` at the concatenation
of `a` and `b`. -/
private theorem hallInner_prod_mul_prod {d e : ℕ} (a : Fin d →₀ ℕ) (b : Fin e →₀ ℕ)
    (x : SymmetricFunction R) :
    hallInner R ((∏ i, of _ (a i) (stableHsymm R (a i))) *
        ∏ j, (of _ (b j) (stableHsymm R (b j)) : SymmetricFunction R)) x =
      (hallInner R).tmul (hallInner R)
        ((∏ i, of _ (a i) (stableHsymm R (a i))) ⊗ₜ ∏ j, of _ (b j) (stableHsymm R (b j)))
        (Coalgebra.comul x) := by
  -- the concatenation of `a` and `b`, on the alphabet `Fin (d + e)`
  set c : Fin (d + e) →₀ ℕ := (a.sumElim b).mapDomain finSumFinEquiv
  have hc : a.sumElim b = c.mapDomain finSumFinEquiv.symm := by
    rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  have hprod (g : ℕ → SymmetricFunction R) : ∏ i, g (c i) = (∏ i, g (a i)) * ∏ j, g (b j) := by
    rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
    simp only [c, Finsupp.mapDomain_apply_of_injective finSumFinEquiv.injective,
      Finsupp.sumElim_inl, Finsupp.sumElim_inr]
  rw [tmul_hallInner_prod_of_stableHsymm_tmul, splitSpecialization_comul, hc,
    coeff_rename_mapDomain _ finSumFinEquiv.symm.injective, ← hallInner_prod_of_stableHsymm]
  exact congrArg (hallInner R · x) (hprod fun k => of _ k (stableHsymm R k)).symm

/-- **The comultiplication is adjoint to the multiplication**: `⟨f g, h⟩ = ⟨f ⊗ g, Δ h⟩`, the form
on `Λ_R ⊗ Λ_R` being the tensor square of the Hall inner product. -/
theorem hallInner_mul (f g x : SymmetricFunction R) :
    hallInner R (f * g) x =
      (hallInner R).tmul (hallInner R) (f ⊗ₜ g) (Coalgebra.comul x) := by
  have h : (LinearMap.mul R (SymmetricFunction R)).compr₂ ((hallInner R).flip x) =
      (TensorProduct.mk R _ _).compr₂
        (((hallInner R).tmul (hallInner R)).flip (Coalgebra.comul x)) :=
    LinearMap.ext_basis (hsymmPartBasis R) (hsymmPartBasis R) fun μ ν => by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
        TensorProduct.mk_apply, hsymmPartBasis_eq_prod]
      exact hallInner_prod_mul_prod _ _ x
  exact LinearMap.congr_fun₂ h f g

/-- **The antipode is self-adjoint**: `⟨S f, g⟩ = ⟨f, S g⟩`. In degree `n` the antipode is
`(-1)^n ω`, and `ω` is an isometric involution preserving degrees. -/
theorem hallInner_antipode (x y : SymmetricFunction R) :
    hallInner R (HopfAlgebraStruct.antipode R x) y =
      hallInner R x (HopfAlgebraStruct.antipode R y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | of m f =>
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']
  | of k g =>
  simp only [antipode_of, omega_of, map_smul, LinearMap.smul_apply]
  by_cases h : m = k
  · subst h
    rw [hallInner_of_of, hallInner_of_of, ← stableHallInner_stableOmega (f := stableOmega R m f),
      stableOmega_stableOmega]
  · simp [h]

/-- **Swapping the tensor factors is self-adjoint for the tensor square of the Hall inner
product**: swapping the factors of an element of `Λ_R ⊗ Λ_R` swaps the factors of the pure
tensors it is paired with. -/
theorem tmul_hallInner_comm (x y : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (x ⊗ₜ y) (Algebra.TensorProduct.comm R _ _ t) =
      (hallInner R).tmul (hallInner R) (y ⊗ₜ x) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp [mul_comm]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- **`id ⊗ ω` is self-adjoint for the tensor square of the Hall inner product**: applying it to
an element of `Λ_R ⊗ Λ_R` applies `ω` to the second factor of the pure tensors it is paired
with. -/
theorem tmul_hallInner_map_omega (x y : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (x ⊗ₜ y)
        (Algebra.TensorProduct.map (AlgHom.id R _) (omega R).toAlgHom t) =
      (hallInner R).tmul (hallInner R) (x ⊗ₜ omega R y) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp [hallInner_omega_left]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- **The coordinates in the basis of tensor products of Schur functions are pairings**: the
coordinate of an element of `Λ_R ⊗ Λ_R` at `s_α ⊗ s_β` is its pairing with `s_α ⊗ s_β` for the
tensor square of the Hall inner product. -/
theorem tensorProduct_schurBasis_repr (t : SymmetricFunction R ⊗[R] SymmetricFunction R)
    (α β : Σ n : ℕ, n.Partition) :
    ((schurBasis R).tensorProduct (schurBasis R)).repr t (α, β) =
      (hallInner R).tmul (hallInner R) (schurBasis R α ⊗ₜ schurBasis R β) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [Module.Basis.tensorProduct_repr_tmul_apply, LinearMap.BilinForm.tensorDistrib_tmul,
      hallInner_def, Module.Basis.toDual_apply_right, Module.Basis.toDual_apply_right, smul_eq_mul,
      mul_comm]
  | add s t hs ht => rw [map_add, map_add, Finsupp.add_apply, hs, ht]

end SymmetricFunction

end TauCeti
