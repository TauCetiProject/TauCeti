/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PolynomialLaw.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Ground values and the polynomial law of a linear map

An `R`-linear map `u : M →ₗ[R] N` induces the polynomial law `u.toPolynomialLaw : M →ₚₗ[R] N`
whose component at a commutative `R`-algebra `S` is the base change
`u.baseChange S : S ⊗[R] M → S ⊗[R] N`. These are exactly the polynomial laws which are homogeneous
of degree one (see `TauCeti.RingTheory.PolynomialLaw.Homogeneous`).

## Main declarations

* `PolynomialLaw.rid_toFun_one_tmul`: a law with values in the base semiring recovers its
  ground values after any scalar extension.
* `PolynomialLaw.map_rid_toFun`: the values of a law in the base semiring, read in the coefficient
  algebra, are compatible with algebra maps.
* `PolynomialLaw.ground_comp`: the ground map of a composite law is the composite of the ground
  maps.
* `LinearMap.toPolynomialLaw`: the polynomial law induced by a linear map.
* `LinearMap.toPolynomialLaw_toFun`: its component at an algebra in any universe is the base
  change of the linear map.
* `LinearMap.ground_toPolynomialLaw`, `LinearMap.toPolynomialLaw_injective`: the ground map of
  `u.toPolynomialLaw` is `u`, so a linear map is determined by its polynomial law.
* `LinearMap.toPolynomialLaw_id`, `LinearMap.toPolynomialLaw_comp`: compatibility with identities
  and composition.
* `LinearMap.toPolynomialLawₗ`: `LinearMap.toPolynomialLaw` as an `R`-linear map.

## References

* N. Roby, *Lois polynômes et lois formelles en théorie des modules*, Ann. Sci. École Norm.
  Sup. (3) 80 (1963), 213-348
-/

public section

noncomputable section

universe u

open TensorProduct

/-- After scalar extension, a scalar-valued polynomial law sends `1 ⊗ x` to the image of its
ground value, under the identification `S ⊗[R] R ≃ₐ[R] S`. -/
theorem PolynomialLaw.rid_toFun_one_tmul {R : Type u} [CommSemiring R]
    {M S : Type*} [AddCommMonoid M] [Module R M] [CommSemiring S] [Algebra R S]
    (f : M →ₚₗ[R] R) (x : M) :
    Algebra.TensorProduct.rid R R S (f.toFun S (1 ⊗ₜ[R] x)) = algebraMap R S (f.ground x) := by
  rw [← PolynomialLaw.one_tmul_ground, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]

/-- The values of a scalar-valued polynomial law, read in `S` through `S ⊗[R] R ≃ S`, are compatible
with every algebra map `φ : S →ₐ[R] S'`. -/
theorem PolynomialLaw.map_rid_toFun {R : Type u} [CommSemiring R] {M S S' : Type*}
    [AddCommMonoid M] [Module R M] [CommSemiring S] [Algebra R S] [CommSemiring S'] [Algebra R S']
    (f : M →ₚₗ[R] R) (φ : S →ₐ[R] S') (x : S ⊗[R] M) :
    φ (Algebra.TensorProduct.rid R R S (f.toFun S x)) =
      Algebra.TensorProduct.rid R R S' (f.toFun S' (φ.toLinearMap.rTensor M x)) := by
  rw [← f.isCompat_apply φ x]
  induction f.toFun S x using TensorProduct.inductionOn with
  | tmul s a => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The ground map of a composite polynomial law is the composite of the ground maps. -/
@[simp]
theorem PolynomialLaw.ground_comp {R : Type u} [CommSemiring R] {M N P : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    (g : N →ₚₗ[R] P) (f : M →ₚₗ[R] N) (m : M) : (g.comp f).ground m = g.ground (f.ground m) := by
  rw [ground_apply, ground_apply, one_tmul_ground_apply', comp_toFun', Function.comp_apply]

namespace LinearMap

variable {R : Type u} [CommSemiring R] {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- The polynomial law `M →ₚₗ[R] N` induced by an `R`-linear map `u`: its component at a
commutative `R`-algebra `S` is the base change `u.baseChange S : S ⊗[R] M → S ⊗[R] N`. -/
def toPolynomialLaw (u : M →ₗ[R] N) : M →ₚₗ[R] N where
  toFun' S _ _ := u.baseChange S
  isCompat' φ := funext fun x ↦ rTensor_baseChange φ x u

/-- The component of `u.toPolynomialLaw` at an `R`-algebra in the universe of `R` is the base
change of `u`; `LinearMap.toPolynomialLaw_toFun` extends this to all universes. -/
theorem toPolynomialLaw_toFun' (u : M →ₗ[R] N) (S : Type u) [CommSemiring S] [Algebra R S] :
    u.toPolynomialLaw.toFun' S = u.baseChange S :=
  (rfl)

/-- The component of `u.toPolynomialLaw` at an `R`-algebra in an arbitrary universe is the base
change of `u`. -/
@[simp]
theorem toPolynomialLaw_toFun (u : M →ₗ[R] N) (S : Type*) [CommSemiring S] [Algebra R S] :
    u.toPolynomialLaw.toFun S = u.baseChange S := by
  ext x
  obtain ⟨n, ψ, p, rfl⟩ := PolynomialLaw.exists_lift x
  rw [← PolynomialLaw.isCompat_apply, ← PolynomialLaw.toFun'_eq_toFun, toPolynomialLaw_toFun']
  exact rTensor_baseChange ψ p u

/-- The ground map of the polynomial law of a linear map `u` is `u`. -/
@[simp]
theorem ground_toPolynomialLaw (u : M →ₗ[R] N) : u.toPolynomialLaw.ground = u := by
  ext m
  simp [PolynomialLaw.ground_apply]

/-- A linear map is determined by its polynomial law. -/
theorem toPolynomialLaw_injective :
    Function.Injective (toPolynomialLaw : (M →ₗ[R] N) → M →ₚₗ[R] N) := fun u v huv ↦ by
  ext m
  simpa using congr(PolynomialLaw.ground $huv m)

@[simp]
theorem toPolynomialLaw_inj {u v : M →ₗ[R] N} : u.toPolynomialLaw = v.toPolynomialLaw ↔ u = v :=
  toPolynomialLaw_injective.eq_iff

/-- The identity linear map induces the identity polynomial law. -/
@[simp]
theorem toPolynomialLaw_id : (LinearMap.id : M →ₗ[R] M).toPolynomialLaw = PolynomialLaw.id := by
  ext S _ _ x
  simp only [toPolynomialLaw_toFun', PolynomialLaw.id_apply', baseChange_id, LinearMap.id_apply,
    id_eq]

/-- The polynomial law of `v ∘ₗ u` is the composite of the polynomial laws of `v` and `u`. -/
@[simp]
theorem toPolynomialLaw_comp (v : N →ₗ[R] P) (u : M →ₗ[R] N) :
    (v ∘ₗ u).toPolynomialLaw = v.toPolynomialLaw.comp u.toPolynomialLaw := by
  ext S _ _ x
  simp only [toPolynomialLaw_toFun', PolynomialLaw.comp_toFun', baseChange_comp,
    LinearMap.coe_comp]

@[simp]
theorem toPolynomialLaw_zero : (0 : M →ₗ[R] N).toPolynomialLaw = 0 := by
  ext S _ _ x
  simp

@[simp]
theorem toPolynomialLaw_add (u v : M →ₗ[R] N) :
    (u + v).toPolynomialLaw = u.toPolynomialLaw + v.toPolynomialLaw := by
  ext S _ _ x
  simp [baseChange_add]

@[simp]
theorem toPolynomialLaw_smul (r : R) (u : M →ₗ[R] N) :
    (r • u).toPolynomialLaw = r • u.toPolynomialLaw := by
  ext S _ _ x
  simp [baseChange_smul]

variable (R M N) in
/-- `LinearMap.toPolynomialLaw`, bundled as an `R`-linear map. -/
def toPolynomialLawₗ : (M →ₗ[R] N) →ₗ[R] M →ₚₗ[R] N where
  toFun := toPolynomialLaw
  map_add' := toPolynomialLaw_add
  map_smul' := toPolynomialLaw_smul

@[simp]
theorem toPolynomialLawₗ_apply (u : M →ₗ[R] N) : toPolynomialLawₗ R M N u = u.toPolynomialLaw :=
  (rfl)

theorem toPolynomialLawₗ_injective : Function.Injective (toPolynomialLawₗ R M N) :=
  toPolynomialLaw_injective

end LinearMap
