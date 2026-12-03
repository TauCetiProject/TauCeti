/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import TauCeti.RingTheory.PolynomialLaw.Determinant
public import TauCeti.RingTheory.PolynomialLaw.Kernel
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.RingTheory.PolynomialLaw.Nilpotent
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The kernel of a determinant

Let `D` be a `d`-dimensional determinant on an `A`-algebra `R`, over a commutative ring `A`. Its
kernel `Ker(D)` is the kernel `PolynomialLaw.ker` of the underlying polynomial law: the `x ∈ R`
with `D_S(b ⊗ x + m) = D_S(m)` for every commutative `A`-algebra `S`, `b ∈ S` and
`m ∈ S ⊗[A] R`. This file characterises it through the values of `D` near `1`: `x ∈ Ker(D)` if
and only if `D_S(1 + (1 ⊗ x) y) = 1` for every `S` and every `y ∈ S ⊗[A] R`, if and only if
`D_S(1 + y (1 ⊗ x)) = 1` for all such `S` and `y`.

The same argument shows that `D_S` is unchanged by adding `(1 ⊗ x) y` or `y (1 ⊗ x)` for
`x ∈ Ker(D)`, so `Ker(D)` is a two-sided ideal of `R`. It is proper when `d ≠ 0` and `R` is
nontrivial, and it is all of `R` in dimension zero, where `D` is the constant law `1`.

## Main declarations

* `TauCeti.Determinant.toFun_add_tmul_mul_of_mem_ker`,
  `TauCeti.Determinant.toFun_add_mul_tmul_of_mem_ker`: for `x ∈ Ker(D)`, the law `D_S` is
  unchanged by adding `(1 ⊗ x) y` or `y (1 ⊗ x)`.
* `TauCeti.Determinant.mem_ker_iff_forall_toFun_one_add_tmul_mul`,
  `TauCeti.Determinant.mem_ker_iff_forall_toFun_one_add_mul_tmul`: `x ∈ Ker(D)` if and only if
  `D_S(1 + (1 ⊗ x) y) = 1`, or equivalently `D_S(1 + y (1 ⊗ x)) = 1`, for all `S` and `y`.
* `TauCeti.Determinant.mul_mem_ker_left`, `TauCeti.Determinant.mul_mem_ker_right`: the kernel is
  closed under multiplication by elements of `R` on either side.
* `TauCeti.Determinant.ker`: the kernel as a two-sided ideal of `R`, with
  `TauCeti.Determinant.mem_ker`.
* `TauCeti.Determinant.ker_ne_top`: the kernel is proper when `d ≠ 0` and `R` is nontrivial;
  `TauCeti.Determinant.ker_eq_top_of_dim_zero`: it is `⊤` in dimension zero.

## Implementation notes

The proofs reduce to units. If `w` is a unit and `x ∈ Ker(D)`, then
`w + (1 ⊗ x) y = (1 + (1 ⊗ x) y w⁻¹) w`, while `(w⁻¹ + 1 ⊗ x) w = 1 + (1 ⊗ x) w`, and `D` does not
see the term `1 ⊗ x` added to `w⁻¹`. Elements of the form `1 + t • y` with `t` a nilpotent scalar
are units, and `PolynomialLaw.toFun_add_eq_of_forall_isNilpotent` passes from these to `t = 1`.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*](https://arxiv.org/abs/0809.0415), §1.17 and
  Lemma 1.19, pp. 16–17
-/

public section

noncomputable section

universe u v

open TensorProduct

namespace TauCeti.Determinant

section Semiring

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}
  {D : Determinant A R d} {x : R}

/-- To prove `D_S(m + z) = D_S(m)` it suffices to prove `D_T(w + z) = D_T(w)` for the units `w`,
after every change of coefficients `S → T`. -/
private theorem toFun_add_eq_of_forall_isUnit {S : Type v} [CommSemiring S] [Algebra A S]
    (m z : S ⊗[A] R)
    (h : ∀ (T : Type v) [CommRing T] [Algebra A T] (φ : S →ₐ[A] T) (w : T ⊗[A] R), IsUnit w →
      D.toLaw.toFun T (w + φ.toLinearMap.rTensor R z) = D.toLaw.toFun T w) :
    D.toLaw.toFun S (m + z) = D.toLaw.toFun S m := by
  -- `S ⊗[A] R` is an `A`-algebra over the ring `A`, hence a ring, which provides `m - 1`.
  let : Ring (S ⊗[A] R) := Algebra.semiringToRing A
  have := PolynomialLaw.toFun_add_eq_of_forall_isNilpotent D.toLaw D.toLaw (a₁ := z + 1)
    (b₁ := m - 1) (a₂ := 1) (b₂ := m - 1) fun T _ _ φ t ht ↦ ?_
  · rwa [add_add_sub_cancel, add_sub_cancel, add_comm] at this
  let : Ring (T ⊗[A] R) := Algebra.semiringToRing A
  have hu : IsUnit (1 + t • φ.toLinearMap.rTensor R (m - 1)) := by
    refine IsNilpotent.isUnit_one_add ?_
    rw [Algebra.smul_def]
    exact (Algebra.commute_algebraMap_left t _).isNilpotent_mul_right (ht.map _)
  have h1 : φ.toLinearMap.rTensor R (1 : S ⊗[A] R) = 1 := by
    simp [AlgHom.rTensor_toLinearMap_apply]
  rw [map_add, h1, ← h T φ _ hu]
  congr 1
  abel

/-- If `D_S(1 + (1 ⊗ x) y) = 1` for every `y`, then `D_S(w + (1 ⊗ x) y) = D_S(w)` for every unit
`w` and every `y`. -/
private theorem toFun_add_tmul_mul_of_isUnit {S : Type*} [CommSemiring S] [Algebra A S]
    (hS : ∀ y : S ⊗[A] R, D.toLaw.toFun S (1 + (1 ⊗ₜ x) * y) = 1) {w : S ⊗[A] R} (hw : IsUnit w)
    (y : S ⊗[A] R) :
    D.toLaw.toFun S (w + (1 ⊗ₜ x) * y) = D.toLaw.toFun S w := by
  obtain ⟨w, rfl⟩ := hw
  have h : (w : S ⊗[A] R) + ((1 : S) ⊗ₜ[A] x) * y = (1 + ((1 : S) ⊗ₜ[A] x) * (y * ↑w⁻¹)) * w := by
    rw [add_mul, one_mul, mul_assoc, mul_assoc, Units.inv_mul, mul_one, add_comm]
  rw [h, D.isMultiplicative.toFun_mul, hS, one_mul]

/-- If `x ∈ Ker(D)`, then `D_S(1 + (1 ⊗ x) w) = 1` for every unit `w`. -/
private theorem toFun_one_add_tmul_mul_of_isUnit (hx : x ∈ D.toLaw.ker) {S : Type*}
    [CommSemiring S] [Algebra A S] {w : S ⊗[A] R} (hw : IsUnit w) :
    D.toLaw.toFun S (1 + (1 ⊗ₜ x) * w) = 1 := by
  obtain ⟨w, rfl⟩ := hw
  have h : (1 : S ⊗[A] R) + ((1 : S) ⊗ₜ[A] x) * w = ((1 : S) ⊗ₜ[A] x + ↑w⁻¹) * w := by
    rw [add_mul, Units.inv_mul, add_comm]
  rw [h, D.isMultiplicative.toFun_mul, PolynomialLaw.toFun_add_tmul_of_mem_ker hx,
    ← D.isMultiplicative.toFun_mul, Units.inv_mul, D.isMultiplicative.toFun_one]

/-- If `x ∈ Ker(D)`, then `D_S(1 + (1 ⊗ x) y) = 1` for every commutative `A`-algebra `S` and
every `y ∈ S ⊗[A] R` ([Chenevier, Lemma 1.19(i)](https://arxiv.org/abs/0809.0415)). -/
theorem toFun_one_add_tmul_mul_of_mem_ker (hx : x ∈ D.toLaw.ker) {S : Type v} [CommSemiring S]
    [Algebra A S] (y : S ⊗[A] R) :
    D.toLaw.toFun S (1 + (1 ⊗ₜ x) * y) = 1 := by
  have := PolynomialLaw.toFun_add_eq_of_forall_isNilpotent D.toLaw D.toLaw (a₁ := 1)
    (b₁ := (1 ⊗ₜ x) * y) (a₂ := 1) (b₂ := 0) fun T _ _ φ t ht ↦ ?_
  · simpa [D.isMultiplicative.toFun_one] using this
  -- `T ⊗[A] R` is an `A`-algebra over the ring `A`, hence a ring, where `1 + t • y` is a unit.
  let : Ring (T ⊗[A] R) := Algebra.semiringToRing A
  set y' := φ.toLinearMap.rTensor R y
  have hu : IsUnit (1 + t • y') := by
    refine IsNilpotent.isUnit_one_add ?_
    rw [Algebra.smul_def]
    exact (Algebra.commute_algebraMap_left t y').isNilpotent_mul_right (ht.map _)
  have h1 : φ.toLinearMap.rTensor R (1 : S ⊗[A] R) = 1 := by
    simp [AlgHom.rTensor_toLinearMap_apply]
  have hxy : φ.toLinearMap.rTensor R ((1 ⊗ₜ x) * y) = (1 ⊗ₜ x) * y' := by
    simp [y', AlgHom.rTensor_toLinearMap_apply]
  -- `1 + (1 ⊗ x) (1 + t • y)` differs from `1 + (1 ⊗ x) (t • y)` by `1 ⊗ x`.
  rw [h1, hxy, map_zero, smul_zero, add_zero, D.isMultiplicative.toFun_one, ← mul_smul_comm,
    ← PolynomialLaw.toFun_add_tmul_of_mem_ker hx T 1, ← toFun_one_add_tmul_mul_of_isUnit hx hu]
  congr 1
  rw [mul_add, mul_one]
  abel

/-- If `x ∈ Ker(D)`, then adding `(1 ⊗ x) y` does not change `D_S`:
`D_S(m + (1 ⊗ x) y) = D_S(m)` for all `m` and `y` in `S ⊗[A] R`. -/
theorem toFun_add_tmul_mul_of_mem_ker (hx : x ∈ D.toLaw.ker) {S : Type v} [CommSemiring S]
    [Algebra A S] (m y : S ⊗[A] R) :
    D.toLaw.toFun S (m + (1 ⊗ₜ x) * y) = D.toLaw.toFun S m := by
  refine toFun_add_eq_of_forall_isUnit m _ fun T _ _ φ w hw ↦ ?_
  have hxy : φ.toLinearMap.rTensor R ((1 ⊗ₜ x) * y) = (1 ⊗ₜ x) * φ.toLinearMap.rTensor R y := by
    simp [AlgHom.rTensor_toLinearMap_apply]
  rw [hxy, toFun_add_tmul_mul_of_isUnit (toFun_one_add_tmul_mul_of_mem_ker hx) hw]

/-- If `x ∈ Ker(D)`, then adding `y (1 ⊗ x)` does not change `D_S`:
`D_S(m + y (1 ⊗ x)) = D_S(m)` for all `m` and `y` in `S ⊗[A] R`. -/
theorem toFun_add_mul_tmul_of_mem_ker (hx : x ∈ D.toLaw.ker) {S : Type v} [CommSemiring S]
    [Algebra A S] (m y : S ⊗[A] R) :
    D.toLaw.toFun S (m + y * (1 ⊗ₜ x)) = D.toLaw.toFun S m := by
  refine toFun_add_eq_of_forall_isUnit m _ fun T _ _ φ w hw ↦ ?_
  obtain ⟨w, rfl⟩ := hw
  have h : (w : T ⊗[A] R) + φ.toLinearMap.rTensor R (y * (1 ⊗ₜ x)) =
      w * (1 + (↑w⁻¹ * φ.toLinearMap.rTensor R y) * ((1 : T) ⊗ₜ[A] x)) := by
    simp [AlgHom.rTensor_toLinearMap_apply, mul_add, ← mul_assoc]
  rw [h, D.isMultiplicative.toFun_mul, D.toFun_one_add_mul_comm,
    toFun_one_add_tmul_mul_of_mem_ker hx, mul_one]

variable (D) in
/-- **The kernel of a determinant** ([Chenevier, Lemma 1.19(i)](https://arxiv.org/abs/0809.0415)).
An element `x ∈ R` lies in `Ker(D)` if and only if `D_S(1 + (1 ⊗ x) y) = 1` for every commutative
`A`-algebra `S` and every `y ∈ S ⊗[A] R`. -/
theorem mem_ker_iff_forall_toFun_one_add_tmul_mul :
    x ∈ D.toLaw.ker ↔ ∀ (S : Type u) [CommSemiring S] [Algebra A S] (y : S ⊗[A] R),
      D.toLaw.toFun S (1 + (1 ⊗ₜ x) * y) = 1 := by
  refine ⟨fun hx S _ _ ↦ toFun_one_add_tmul_mul_of_mem_ker hx, fun h ↦ ?_⟩
  refine PolynomialLaw.mem_ker.mpr fun S _ _ b m ↦ ?_
  rw [PolynomialLaw.toFun'_eq_toFun, add_comm]
  refine toFun_add_eq_of_forall_isUnit m _ fun T _ _ φ w hw ↦ ?_
  have hbx : φ.toLinearMap.rTensor R (b ⊗ₜ x) = (1 ⊗ₜ x) * (φ b ⊗ₜ 1) := by
    simp
  rw [hbx, toFun_add_tmul_mul_of_isUnit (h T) hw]

variable (D) in
/-- An element `x ∈ R` lies in `Ker(D)` if and only if `D_S(1 + y (1 ⊗ x)) = 1` for every
commutative `A`-algebra `S` and every `y ∈ S ⊗[A] R`
([Chenevier, Lemma 1.19(i)](https://arxiv.org/abs/0809.0415)). -/
theorem mem_ker_iff_forall_toFun_one_add_mul_tmul :
    x ∈ D.toLaw.ker ↔ ∀ (S : Type u) [CommSemiring S] [Algebra A S] (y : S ⊗[A] R),
      D.toLaw.toFun S (1 + y * (1 ⊗ₜ x)) = 1 := by
  rw [mem_ker_iff_forall_toFun_one_add_tmul_mul]
  refine forall_congr' fun S ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun y ↦ ?_
  -- `S` is an `A`-algebra over the ring `A`, hence additively cancellative.
  let : CommRing S := (algebraMap A S).commSemiringToCommRing
  rw [D.toFun_one_add_mul_comm]

/-- The kernel of a determinant is closed under left multiplication. -/
theorem mul_mem_ker_left (y : R) (hx : x ∈ D.toLaw.ker) : y * x ∈ D.toLaw.ker := by
  refine PolynomialLaw.mem_ker.mpr fun S _ _ b m ↦ ?_
  rw [PolynomialLaw.toFun'_eq_toFun, add_comm, ← mul_one b,
    ← Algebra.TensorProduct.tmul_mul_tmul, toFun_add_mul_tmul_of_mem_ker hx]

/-- The kernel of a determinant is closed under right multiplication. -/
theorem mul_mem_ker_right (y : R) (hx : x ∈ D.toLaw.ker) : x * y ∈ D.toLaw.ker := by
  refine PolynomialLaw.mem_ker.mpr fun S _ _ b m ↦ ?_
  rw [PolynomialLaw.toFun'_eq_toFun, add_comm, ← one_mul b,
    ← Algebra.TensorProduct.tmul_mul_tmul, toFun_add_tmul_mul_of_mem_ker hx]

end Semiring

section Ring

variable {A : Type u} [CommRing A] {R : Type*} [Ring R] [Algebra A R] {d : ℕ}
  (D : Determinant A R d) {x : R}

/-- The **kernel** `Ker(D)` of a determinant, as a two-sided ideal of `R`: its elements are those
of the kernel `PolynomialLaw.ker` of the underlying law (`TauCeti.Determinant.mem_ker`). -/
def ker : TwoSidedIdeal R :=
  .mk' D.toLaw.ker (Submodule.zero_mem _) (Submodule.add_mem _) (Submodule.neg_mem _)
    (mul_mem_ker_left _) (mul_mem_ker_right _)

@[simp]
theorem mem_ker : x ∈ D.ker ↔ x ∈ D.toLaw.ker :=
  TwoSidedIdeal.mem_mk' ..

/-- The law of a determinant is faithful exactly when its kernel is the zero ideal. -/
theorem isFaithful_toLaw_iff_ker_eq_bot : D.toLaw.IsFaithful ↔ D.ker = ⊥ := by
  rw [PolynomialLaw.isFaithful_iff, TwoSidedIdeal.ext_iff, Submodule.ext_iff]
  simp only [mem_ker, Submodule.mem_bot, TwoSidedIdeal.mem_bot]

/-- In positive dimension the kernel of a determinant on a nontrivial algebra is proper. -/
theorem ker_ne_top [Nontrivial R] (hd : d ≠ 0) : D.ker ≠ ⊤ := by
  intro h
  have h1 : (1 : R) ∈ D.toLaw.ker := (D.mem_ker).mp (h ▸ TwoSidedIdeal.mem_top R)
  -- `D 1 = 1`, while `D 1 = D 0 = 0` since `1 ∈ Ker(D)` and `D` is homogeneous of degree `d`.
  have hA : Nontrivial A := (algebraMap A R).domain_nontrivial
  have h0 : D 0 = 0 := by
    rw [← zero_smul A (0 : R), D.map_smul, zero_pow hd, zero_mul]
  have h10 : D 1 = D 0 := by
    rw [apply_eq_lid_toFun, apply_eq_lid_toFun, ← add_zero ((1 : A) ⊗ₜ[A] (1 : R)),
      PolynomialLaw.toFun_add_tmul_of_mem_ker h1, tmul_zero]
  exact one_ne_zero (D.map_one.symm.trans (h10.trans h0))

/-- The kernel of a determinant of dimension zero, the constant law `1`, is all of `R`. -/
@[simp]
theorem ker_eq_top_of_dim_zero (D : Determinant A R 0) : D.ker = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ (D.mem_ker).mpr <| PolynomialLaw.mem_ker.mpr fun S _ _ b m ↦ ?_
  rw [PolynomialLaw.toFun'_eq_toFun, toFun_eq_one_of_dim_zero, toFun_eq_one_of_dim_zero]

end Ring

end TauCeti.Determinant
