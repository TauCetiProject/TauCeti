/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.MonoidAlgebra.SumTmul

/-!
# Base change of a monoid algebra

For a commutative semiring `R`, an `R`-algebra `S` and a monoid `G`, the base change
`R[G] ⊗[R] S` of the monoid algebra is the monoid algebra `S[G]`: `x ⊗ s` is sent to `s • x'`,
where `x'` is `x` with its coefficients pushed forward to `S`. Mathlib's
`MonoidAlgebra.scalarTensorEquiv` is this isomorphism, with the two tensor factors in the other
order, for a *commutative* monoid and coefficient semiring; the version here requires neither
`G` nor `S` to be commutative, so it applies to the group algebra of a nonabelian finite group.

The additive version `R[G] ⊗[R] S ≃ₐ[R] S[G]`, for an additive monoid `G`, covers Laurent
polynomials: at `G = ℤ` it is `R[T;T⁻¹] ⊗[R] S ≃ₐ[R] S[T;T⁻¹]`, again for noncommutative `S`.

One application of the multiplicative version is semisimplicity. When `k` is a field in which
the order of a finite group `G` is nonzero, Maschke's theorem makes `k[G]` semisimple, hence so
is the base change `R[G] ⊗[R] k` of the group algebra over any commutative ring `R` mapping to
`k`. The rationalisation `ℤ_p[G] ⊗[ℤ_p] ℚ_p` of an integral group ring is the case this is used
for.

## Main definitions

* `MonoidAlgebra.tensorAlgEquiv`: the `R`-algebra isomorphism `R[G] ⊗[R] S ≃ₐ[R] S[G]`.
* `MonoidAlgebra.tensorCommAlgEquiv`: the `R`-algebra isomorphism `S ⊗[R] R[G] ≃ₐ[R] S[G]`,
  with the tensor factors in the other order.
* `MonoidAlgebra.tensorCommAlgEquivL`: the `S`-algebra upgrade of `tensorCommAlgEquiv` for a
  commutative semiring `S`, the isomorphism `S ⊗[R] R[G] ≃ₐ[S] S[G]`.
* `AddMonoidAlgebra.tensorAlgEquiv`: the `R`-algebra isomorphism `R[G] ⊗[R] S ≃ₐ[R] S[G]` for
  an additive monoid `G`.

## Main results

* `MonoidAlgebra.tensorCommAlgEquiv_rTensor` and `MonoidAlgebra.tensorCommAlgEquivL_rTensor`: the
  identification `S ⊗[R] R[G] ≃ S[G]` is natural in `S`.
* `MonoidAlgebra.tensorCommAlgEquivL_sumTmul_of`: under it, the element `∑_g σ(s_g) ⊗ g` built by
  `MonoidAlgebra.sumTmul` from `∑_g s_g g` is `∑_g σ(s_g) g`.
* `TauCeti.MonoidAlgebra.isTensorProduct_mul_mapAlgHom`: the same identification stated with
  Mathlib's `IsTensorProduct`: `S[G]` is the tensor product of `S` and `R[G]` through
  `s ⊗ x ↦ single 1 s * x'`.
* `MonoidAlgebra.isSemisimpleRing_tensor`: `R[G] ⊗[R] k` is a semisimple ring when `k` is
  a field in which the order of the finite group `G` is nonzero.
-/

public section

namespace MonoidAlgebra

open TensorProduct

section Equiv

variable (R : Type*) [CommSemiring R] (S : Type*) [Semiring S] [Algebra R S]
  (G : Type*) [Monoid G]

private theorem commute_mapAlgHom_single (x : MonoidAlgebra R G) (s : S) :
    Commute (mapAlgHom G (Algebra.ofId R S) x) (single 1 s) := by
  rw [Commute, SemiconjBy]
  ext m
  simp [coeff_mul_single_one, coeff_single_one_mul, Algebra.commutes]

/-- The forward direction of `tensorAlgEquiv`, as an `R`-algebra homomorphism out of the tensor
product: `x ⊗ s ↦ x' * s`, where `x'` has the coefficients of `x` pushed forward to `S`. -/
private noncomputable def toMonoidAlgebra :
    MonoidAlgebra R G ⊗[R] S →ₐ[R] MonoidAlgebra S G :=
  Algebra.TensorProduct.lift (mapAlgHom G (Algebra.ofId R S))
    singleOneAlgHom (commute_mapAlgHom_single R S G)

/-- The inverse direction of `tensorAlgEquiv`, as an `R`-algebra homomorphism:
`single m s ↦ single m 1 ⊗ s`. -/
private noncomputable def ofMonoidAlgebra :
    MonoidAlgebra S G →ₐ[R] MonoidAlgebra R G ⊗[R] S :=
  liftNCAlgHom Algebra.TensorProduct.includeRight
    ((Algebra.TensorProduct.includeLeft (S := R)).toMonoidHom.comp (of R G))
    fun s m ↦ (Commute.one_left (of R G m)).tmul (Commute.one_right s)

private theorem toMonoidAlgebra_tmul (x : MonoidAlgebra R G) (s : S) :
    toMonoidAlgebra R S G (x ⊗ₜ s) = mapAlgHom G (Algebra.ofId R S) x * single 1 s :=
  Algebra.TensorProduct.lift_tmul ..

private theorem ofMonoidAlgebra_single (m : G) (s : S) :
    ofMonoidAlgebra R S G (single m s) = single m 1 ⊗ₜ s := by
  simp [ofMonoidAlgebra, Algebra.TensorProduct.tmul_mul_tmul]

/-- **Base change of a monoid algebra.** For an `R`-algebra `S`, the base change
`R[G] ⊗[R] S` of the monoid algebra of an arbitrary monoid `G` is the monoid algebra `S[G]`,
by `x ⊗ s ↦ s • x'` where `x'` has the coefficients of `x` pushed forward to `S`. -/
noncomputable def tensorAlgEquiv : MonoidAlgebra R G ⊗[R] S ≃ₐ[R] MonoidAlgebra S G :=
  AlgEquiv.ofAlgHom (toMonoidAlgebra R S G) (ofMonoidAlgebra R S G)
    (by ext <;> simp [ofMonoidAlgebra_single, toMonoidAlgebra_tmul])
    (by ext <;> simp [ofMonoidAlgebra_single, toMonoidAlgebra_tmul, ← one_def])

@[simp]
theorem tensorAlgEquiv_tmul (x : MonoidAlgebra R G) (s : S) :
    tensorAlgEquiv R S G (x ⊗ₜ s) = s • mapAlgHom G (Algebra.ofId R S) x := by
  ext m
  simp [tensorAlgEquiv, toMonoidAlgebra_tmul, coeff_mul_single_one, Algebra.commutes]

@[simp]
theorem tensorAlgEquiv_symm_single (m : G) (s : S) :
    (tensorAlgEquiv R S G).symm (single m s) = single m 1 ⊗ₜ s :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

/-- **Base change of a monoid algebra, with the tensor factors commuted.** For an
`R`-algebra `S`, the base change `S ⊗[R] R[G]` of the monoid algebra of an arbitrary
monoid `G` is the monoid algebra `S[G]`: swap the tensor factors and apply
`tensorAlgEquiv`. -/
noncomputable def tensorCommAlgEquiv : S ⊗[R] MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra S G :=
  (Algebra.TensorProduct.comm R (MonoidAlgebra R G) S).symm.trans (tensorAlgEquiv R S G)

@[simp]
theorem tensorCommAlgEquiv_tmul (s : S) (x : MonoidAlgebra R G) :
    tensorCommAlgEquiv R S G (s ⊗ₜ x) = s • mapAlgHom G (Algebra.ofId R S) x := by
  rw [tensorCommAlgEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.comm_symm_tmul,
    tensorAlgEquiv_tmul]

/-- The inverse of `tensorCommAlgEquiv` sends a monomial `single m s` to the pure tensor
`s ⊗ₜ single m 1`. -/
@[simp]
theorem tensorCommAlgEquiv_symm_single (m : G) (s : S) :
    (tensorCommAlgEquiv R S G).symm (single m s) = s ⊗ₜ single m 1 :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

/-- `tensorCommAlgEquiv` sends a pure tensor `1 ⊗ₜ x` to the coefficient extension of
`x` along `R → S`. -/
theorem tensorCommAlgEquiv_one_tmul (x : MonoidAlgebra R G) :
    tensorCommAlgEquiv R S G (1 ⊗ₜ x) = MonoidAlgebra.map (algebraMap R S) x := by
  rw [tensorCommAlgEquiv_tmul, one_smul]
  ext m
  simp [MonoidAlgebra.coeff_map, MonoidAlgebra.coeff_mapAlgHom]

/-- `tensorCommAlgEquiv` is natural in the new scalars: extending them along an `R`-algebra map
`φ : S →ₐ[R] S'` corresponds to applying `φ` to the coefficients. -/
theorem tensorCommAlgEquiv_rTensor {S' : Type*} [Semiring S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (x : S ⊗[R] MonoidAlgebra R G) :
    tensorCommAlgEquiv R S' G (φ.toLinearMap.rTensor _ x) =
      mapRingHom G (φ : S →+* S') (tensorCommAlgEquiv R S G x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    ext g
    simp

end Equiv

section EquivL

variable (R : Type*) [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]
  (G : Type*) [Monoid G]

/-- **Base change of a monoid algebra, as an equivalence over the new scalars.** For a
commutative semiring `S` that is an `R`-algebra, the `R`-algebra equivalence
`tensorCommAlgEquiv` upgrades to an `S`-algebra equivalence `S ⊗[R] R[G] ≃ₐ[S] S[G]`: the
same ring equivalence, promoted along the fact that it fixes the scalars from `S`. -/
noncomputable def tensorCommAlgEquivL :
    S ⊗[R] MonoidAlgebra R G ≃ₐ[S] MonoidAlgebra S G :=
  AlgEquiv.ofCommutes (MonoidAlgebra.tensorCommAlgEquiv R S G).toRingEquiv (by
    intro s
    simp [Algebra.TensorProduct.algebraMap_def, MonoidAlgebra.tensorCommAlgEquiv_tmul,
      MonoidAlgebra.one_def, MonoidAlgebra.smul_single])

/-- `tensorCommAlgEquivL` agrees with `tensorCommAlgEquiv` as a function: the
`S`-algebra equivalence is the same underlying equivalence, promoted along the fact
that it fixes the scalars from `S`. -/
theorem tensorCommAlgEquivL_apply (x : S ⊗[R] MonoidAlgebra R G) :
    tensorCommAlgEquivL R S G x = tensorCommAlgEquiv R S G x := by
  rw [tensorCommAlgEquivL]
  exact AlgEquiv.ofCommutes_apply _ _ x

/-- The inverse of `tensorCommAlgEquivL` agrees with the inverse of
`tensorCommAlgEquiv` as a function. -/
theorem tensorCommAlgEquivL_symm_apply (x : MonoidAlgebra S G) :
    (tensorCommAlgEquivL R S G).symm x = (tensorCommAlgEquiv R S G).symm x := by
  rw [AlgEquiv.symm_apply_eq, tensorCommAlgEquivL_apply, AlgEquiv.apply_symm_apply]

@[simp]
theorem tensorCommAlgEquivL_tmul (s : S) (x : MonoidAlgebra R G) :
    tensorCommAlgEquivL R S G (s ⊗ₜ x) = s • mapAlgHom G (Algebra.ofId R S) x := by
  rw [tensorCommAlgEquivL_apply]
  exact tensorCommAlgEquiv_tmul R S G s x

/-- The inverse of `tensorCommAlgEquivL` sends a monomial `single m s` to the pure tensor
`s ⊗ₜ single m 1`. -/
@[simp]
theorem tensorCommAlgEquivL_symm_single (m : G) (s : S) :
    (tensorCommAlgEquivL R S G).symm (single m s) = s ⊗ₜ single m 1 := by
  rw [tensorCommAlgEquivL_symm_apply]
  exact tensorCommAlgEquiv_symm_single R S G m s

/-- `tensorCommAlgEquivL` sends a pure tensor `1 ⊗ₜ x` to the coefficient extension of
`x` along `R → S`. -/
theorem tensorCommAlgEquivL_one_tmul (x : MonoidAlgebra R G) :
    tensorCommAlgEquivL R S G (1 ⊗ₜ x) = MonoidAlgebra.map (algebraMap R S) x := by
  rw [tensorCommAlgEquivL_apply]
  exact tensorCommAlgEquiv_one_tmul R S G x

/-- The inverse of `tensorCommAlgEquivL` sends the coefficient extension of `x` along `R → S`
to the pure tensor `1 ⊗ₜ x`. -/
@[simp]
theorem tensorCommAlgEquivL_symm_mapRingHom (x : MonoidAlgebra R G) :
    (tensorCommAlgEquivL R S G).symm (mapRingHom G (algebraMap R S) x) = 1 ⊗ₜ x :=
  (AlgEquiv.symm_apply_eq _).2 (tensorCommAlgEquivL_one_tmul R S G x).symm

/-- `tensorCommAlgEquivL` is natural in the new scalars: extending them along an `R`-algebra map
`φ : S →ₐ[R] S'` corresponds to applying `φ` to the coefficients. -/
theorem tensorCommAlgEquivL_rTensor {S' : Type*} [CommSemiring S'] [Algebra R S']
    (φ : S →ₐ[R] S') (x : S ⊗[R] MonoidAlgebra R G) :
    tensorCommAlgEquivL R S' G (φ.toLinearMap.rTensor _ x) =
      mapRingHom G (φ : S →+* S') (tensorCommAlgEquivL R S G x) := by
  rw [tensorCommAlgEquivL_apply, tensorCommAlgEquivL_apply, tensorCommAlgEquiv_rTensor]

/-- Under `tensorCommAlgEquivL`, the element `∑_g σ(s_g) ⊗ g` that `sumTmul` builds from
`x = ∑_g s_g g` is `x` with `σ` applied to its coefficients. -/
@[simp]
theorem tensorCommAlgEquivL_sumTmul_of {T : Type*} [CommSemiring T] (σ : T →+* S)
    (x : MonoidAlgebra T G) :
    tensorCommAlgEquivL R S G (sumTmul R (of R G) σ x) = mapRingHom G σ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g s => simp

end EquivL

/-- **Maschke's theorem after base change.** If `k` is a field in which the order of the finite
group `G` is nonzero, then the base change `R[G] ⊗[R] k` of the group algebra over any commutative
ring `R` mapping to `k` is a semisimple ring, being isomorphic to `k[G]`. -/
instance isSemisimpleRing_tensor (R : Type*) [CommRing R] (k : Type*) [Field k] [Algebra R k]
    (G : Type*) [Group G] [NeZero (Nat.card G : k)] :
    IsSemisimpleRing (MonoidAlgebra R G ⊗[R] k) :=
  (tensorAlgEquiv R k G).symm.toRingEquiv.isSemisimpleRing

end MonoidAlgebra

namespace AddMonoidAlgebra

open TensorProduct

variable (R : Type*) [CommSemiring R] (S : Type*) [Semiring S] [Algebra R S]
  (G : Type*) [AddMonoid G]

/-- Base change of an additive monoid algebra sends `x ⊗ s` to the scalar multiple by `s`
of `x` with its coefficients pushed forward from `R` to `S`. -/
noncomputable def tensorAlgEquiv : AddMonoidAlgebra R G ⊗[R] S ≃ₐ[R] AddMonoidAlgebra S G :=
  (Algebra.TensorProduct.congr (toMultiplicativeAlgEquiv R R G) (.refl : S ≃ₐ[R] S)).trans
    ((MonoidAlgebra.tensorAlgEquiv R S (Multiplicative G)).trans
      (toMultiplicativeAlgEquiv R S G).symm)

/-- On pure tensors the base change extends coefficients and multiplies them by the right
tensor factor. -/
@[simp]
theorem tensorAlgEquiv_tmul (x : AddMonoidAlgebra R G) (s : S) :
    tensorAlgEquiv R S G (x ⊗ₜ s) = s • mapAlgHom G (Algebra.ofId R S) x := by
  apply (toMultiplicativeAlgEquiv R S G).injective
  simp only [tensorAlgEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.apply_symm_apply,
    MonoidAlgebra.tensorAlgEquiv_tmul]
  ext g
  simp

/-- The inverse base change sends a single monomial to the tensor of its basis element
with its coefficient. -/
@[simp]
theorem tensorAlgEquiv_symm_single (g : G) (s : S) :
    (tensorAlgEquiv R S G).symm (single g s) = single g 1 ⊗ₜ s := by
  rw [AlgEquiv.symm_apply_eq, tensorAlgEquiv_tmul]
  simp

end AddMonoidAlgebra

namespace TauCeti.MonoidAlgebra

/-- For an `R`-algebra `S` and a monoid `G`, `S[G]` is the tensor product of `S` and `R[G]` over
`R` through the products `single 1 s * x`, with `x` read in `S[G]`. -/
theorem isTensorProduct_mul_mapAlgHom (R S G : Type*) [CommSemiring R] [Semiring S]
    [Algebra R S] [Monoid G] :
    IsTensorProduct ((LinearMap.mul R (_root_.MonoidAlgebra S G)).compl₁₂
      (_root_.MonoidAlgebra.singleOneAlgHom : S →ₐ[R] _root_.MonoidAlgebra S G).toLinearMap
      (_root_.MonoidAlgebra.mapAlgHom G (Algebra.ofId R S)).toLinearMap) :=
  .of_equiv (_root_.MonoidAlgebra.tensorCommAlgEquiv R S G).toLinearEquiv fun s x ↦ by
    ext m
    simp [_root_.MonoidAlgebra.coeff_single_one_mul]

end TauCeti.MonoidAlgebra
