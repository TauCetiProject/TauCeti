/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Hom

import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.ModuleValued
import TauCeti.LinearAlgebra.TensorProduct.Map

/-!
# The exterior covariant derivative of forms with values in `Hom(M, N)`

Let `d : A → Ω` be a derivation with an exterior derivative `D` on `⋀Ω` extending it, and let `∇`
and `∇'` be connections on `A`-modules `M` and `N`, with exterior derivatives `d∇` and `d∇'`
(`TauCeti.ModuleConnection.extDeriv`). A form with values in `Hom(M, N)` is here an `A`-linear map
`φ : M → N ⊗ ⋀Ω`. Its wedge product with an `M`-valued form `x` is
`φ ∧ x = LinearMap.extendMulRight φ x`, an `N`-valued form, and the wedge product `ψ ∧ φ` of forms
with values in `Hom(N, P)` and `Hom(M, N)` is `LinearMap.extendMulRight ψ ∘ₗ φ`.

The *exterior covariant derivative* of `φ` is

`(d∇ φ) m = d∇' (φ m) - (-1) ^ |φ| φ ∧ ∇m`

(`TauCeti.ModuleConnection.homExtDeriv`), the sign given by the grade involution. It is again
`A`-linear in `m`, and it is the unique form with values in `Hom(M, N)` for which
`d∇' (φ ∧ x) = d∇ φ ∧ x + (-1) ^ |φ| φ ∧ d∇ x` holds for every `M`-valued form `x`.

No finiteness of `M` is assumed. When `M` is finitely generated and projective, the forms with
values in `Hom(M, N)` are the elements of `Hom(M, N) ⊗ ⋀Ω`, and `homExtDeriv` is the exterior
derivative of the Hom connection `TauCeti.ModuleConnection.hom`. For a module which is not
projective the Hom connection need not be defined, while the curvature is still a two-form with
values in `End M` and has an exterior covariant derivative.

## Main definitions

* `TauCeti.ModuleConnection.homExtDeriv c c' hD`: the exterior covariant derivative of forms with
  values in `Hom(M, N)`.

## Main results

* `TauCeti.ModuleConnection.extDeriv_extendMulRight`: the Leibniz rule for `φ ∧ x`, and
  `TauCeti.ModuleConnection.eq_homExtDeriv_iff`: it characterizes `d∇ φ`.
* `TauCeti.ModuleConnection.homExtDeriv_extendMulRight_comp`: the Leibniz rule for `ψ ∧ φ`, and
  `TauCeti.ModuleConnection.homExtDeriv_mulRight`: the one for `φ ∧ ξ` with `ξ` a form.
* `TauCeti.ModuleConnection.homExtDeriv_apply_mem_range_lTensor_exteriorPower`: `d∇` raises the
  degree by one.
* `TauCeti.ModuleConnection.homExtDeriv_flip_mk_one_comp_eq_zero_iff`: in degree zero, `d∇ f = 0`
  exactly when `f` is horizontal.
* `TauCeti.ModuleConnection.homExtDeriv_homExtDeriv`: `d∇ (d∇ φ) = K' ∧ φ - φ ∧ K`, where `K` and
  `K'` are the curvatures of `∇` and `∇'`.
* `TauCeti.ModuleConnection.homExtDeriv_addLinearMap`: the change of `d∇` under a change of the two
  connections.
* `TauCeti.ModuleConnection.rTensorHomToHomRTensor_extDeriv_hom`: the comparison with the Hom
  connection.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970),
  (1.0) and (1.1). <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct
open LinearMap (extendMulRight)
open CliffordAlgebra (involute)

namespace TauCeti.ModuleConnection

variable {R A Ω M N P : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]
  [AddCommMonoid M] [Module A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommGroup P] [Module A P] [Module R P] [IsScalarTower R A P]
  {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}

/-- The *exterior covariant derivative* of a form `φ : M → N ⊗ ⋀Ω` with values in `Hom(M, N)`, for
connections `c` on `M` and `c'` on `N`: the `A`-linear map `m ↦ d∇' (φ m) - (-1) ^ |φ| φ ∧ ∇m`, the
sign given by the grade involution (`TauCeti.ModuleConnection.homExtDeriv_apply`). It is `R`-linear
in `φ`, but not `A`-linear. -/
def homExtDeriv (c : ModuleConnection d M) (c' : ModuleConnection d N) (hD : d.IsExtDeriv D) :
    (M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) →ₗ[R] M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω where
  toFun φ :=
    { toFun m := c'.extDeriv hD (φ m) -
        extendMulRight ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ)
          ((ExteriorAlgebra.ι A).lTensor M (c m))
      map_add' m m' := by simp only [map_add]; abel
      map_smul' a m := by
        simp only [map_smul, extDeriv_smul, leibniz, map_add, LinearMap.lTensor_tmul,
          LinearMap.extendMulRight_tmul, LinearMap.comp_apply, RingHom.id_apply, smul_sub]
        abel }
  map_add' φ ψ := by
    ext m
    simp only [LinearMap.add_apply, map_add, LinearMap.comp_add, LinearMap.coe_mk, AddHom.coe_mk]
    abel
  map_smul' r φ := by
    ext m
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      LinearMap.map_smul_of_tower, smul_sub, LinearMap.comp_smul]

/-- The exterior covariant derivative evaluated at `m`: `(d∇ φ) m = d∇' (φ m) - (-1) ^ |φ| φ ∧ ∇m`.
-/
theorem homExtDeriv_apply (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (hD : d.IsExtDeriv D) (φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) (m : M) :
    c.homExtDeriv c' hD φ m = c'.extDeriv hD (φ m) -
      extendMulRight ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ)
        ((ExteriorAlgebra.ι A).lTensor M (c m)) :=
  (rfl)

/-! ### Leibniz rules -/

/-- **The Leibniz rule for the exterior covariant derivative**: for a form `φ` with values in
`Hom(M, N)` and an `M`-valued form `x`, `d∇' (φ ∧ x) = d∇ φ ∧ x + (-1) ^ |φ| φ ∧ d∇ x`. -/
theorem extDeriv_extendMulRight {M : Type*} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (hD : d.IsExtDeriv D)
    (φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) (x : M ⊗[A] ExteriorAlgebra A Ω) :
    c'.extDeriv hD (extendMulRight φ x) =
      extendMulRight (c.homExtDeriv c' hD φ) x +
        extendMulRight ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ)
          (c.extDeriv hD x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m ξ =>
    simp only [LinearMap.extendMulRight_tmul, extDeriv_mulRight, homExtDeriv_apply, map_sub,
      extDeriv_tmul, map_add, LinearMap.extendMulRight_lTensor_mulRight, LinearMap.comp_apply]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]; abel

/-- The Leibniz rule `TauCeti.ModuleConnection.extDeriv_extendMulRight` characterizes the exterior
covariant derivative of `φ`. -/
theorem eq_homExtDeriv_iff {M : Type*} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (hD : d.IsExtDeriv D)
    {φ ψ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω} :
    ψ = c.homExtDeriv c' hD φ ↔ ∀ x, c'.extDeriv hD (extendMulRight φ x) = extendMulRight ψ x +
      extendMulRight ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ)
        (c.extDeriv hD x) := by
  refine ⟨fun h x ↦ h ▸ extDeriv_extendMulRight c c' hD φ x, fun h ↦ LinearMap.ext fun m ↦ ?_⟩
  have hm := (h (m ⊗ₜ 1)).symm.trans (extDeriv_extendMulRight c c' hD φ (m ⊗ₜ 1))
  simpa only [add_left_inj, LinearMap.extendMulRight_tmul_one] using hm

/-- The Leibniz rule for right multiplication by a form `ξ`:
`d∇ (φ ∧ ξ) = d∇ φ ∧ ξ + (-1) ^ |φ| φ ∧ D ξ`. -/
theorem homExtDeriv_mulRight (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (hD : d.IsExtDeriv D) (φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) (ξ : ExteriorAlgebra A Ω) :
    c.homExtDeriv c' hD ((LinearMap.mulRight A ξ).lTensor N ∘ₗ φ) =
      (LinearMap.mulRight A ξ).lTensor N ∘ₗ c.homExtDeriv c' hD φ +
        (LinearMap.mulRight A (D ξ)).lTensor N ∘ₗ
          (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ := by
  -- Moving `ξ` past the one-form `∇m` cancels the sign of the grade involution on `ξ`.
  have h : extendMulRight ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ
      (LinearMap.mulRight A ξ).lTensor N ∘ₗ φ) ∘ₗ (ExteriorAlgebra.ι A).lTensor M =
        (LinearMap.mulRight A ξ).lTensor N ∘ₗ
          extendMulRight ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ) ∘ₗ
            (ExteriorAlgebra.ι A).lTensor M := by
    have hξ (ω : Ω) : LinearMap.mulRight A (ExteriorAlgebra.ι A ω) ∘ₗ
        (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap ∘ₗ LinearMap.mulRight A ξ =
          LinearMap.mulRight A ξ ∘ₗ LinearMap.mulRight A (ExteriorAlgebra.ι A ω) ∘ₗ
            (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap := by
      ext η
      simp [mul_assoc, ExteriorAlgebra.ι_mul_eq_involute_mul]
    ext m ω
    simp [← LinearMap.lTensor_comp_apply, hξ]
  ext m
  have hm := LinearMap.congr_fun h (c m)
  simp only [LinearMap.comp_apply] at hm
  simp only [homExtDeriv_apply, hm, extDeriv_mulRight, LinearMap.comp_apply, LinearMap.add_apply,
    map_sub]
  abel

/-- The Leibniz rule for multiplication by a function:
`d∇ (a • φ) = a • d∇ φ + (-1) ^ |φ| φ ∧ da`. -/
theorem homExtDeriv_smul (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (hD : d.IsExtDeriv D) (a : A) (φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) :
    c.homExtDeriv c' hD (a • φ) = a • c.homExtDeriv c' hD φ +
      (LinearMap.mulRight A (ExteriorAlgebra.ι A (d a))).lTensor N ∘ₗ
        (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ := by
  -- Multiplication by `a` is right multiplication by the central element `algebraMap A _ a`.
  have h (ψ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) :
      a • ψ = (LinearMap.mulRight A (algebraMap A (ExteriorAlgebra A Ω) a)).lTensor N ∘ₗ ψ := by
    rw [Algebra.mulRight_algebraMap, LinearMap.lTensor_smul, LinearMap.lTensor_id,
      LinearMap.smul_comp, LinearMap.id_comp]
  rw [h, homExtDeriv_mulRight, hD.map_algebraMap_eq_ι, ← h]

/-- The exterior covariant derivative anticommutes with the grade involution. -/
theorem homExtDeriv_involute (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (hD : d.IsExtDeriv D) (φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) :
    c.homExtDeriv c' hD
        ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ) =
      -((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ
        c.homExtDeriv c' hD φ) := by
  ext m
  simp only [homExtDeriv_apply, LinearMap.comp_apply, LinearMap.neg_apply, extDeriv_involute,
    map_sub, LinearMap.lTensor_extendMulRight
      (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap (by simp),
    ExteriorAlgebra.involute_lTensor_of_mem_range_lTensor_exteriorPower
      (ExteriorAlgebra.lTensor_ι_mem_range_lTensor_exteriorPower (c m)), pow_one, map_smul,
    neg_smul, one_smul]
  abel

/-- **The Leibniz rule for the wedge product of forms with values in homomorphisms**: for `ψ` with
values in `Hom(N, P)` and `φ` with values in `Hom(M, N)`,
`d∇ (ψ ∧ φ) = d∇ ψ ∧ φ + (-1) ^ |ψ| ψ ∧ d∇ φ`. -/
theorem homExtDeriv_extendMulRight_comp (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (c'' : ModuleConnection d P) (hD : d.IsExtDeriv D)
    (ψ : N →ₗ[A] P ⊗[A] ExteriorAlgebra A Ω) (φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) :
    c.homExtDeriv c'' hD (extendMulRight ψ ∘ₗ φ) =
      extendMulRight (c'.homExtDeriv c'' hD ψ) ∘ₗ φ +
        extendMulRight ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor P ∘ₗ ψ) ∘ₗ
          c.homExtDeriv c' hD φ := by
  have h : (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor P ∘ₗ
      extendMulRight ψ ∘ₗ φ =
        extendMulRight ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor P ∘ₗ ψ) ∘ₗ
          (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ :=
    LinearMap.ext fun m ↦ LinearMap.lTensor_extendMulRight _ (by simp) ψ (φ m)
  ext m
  simp only [homExtDeriv_apply, h, LinearMap.extendMulRight_extendMulRight_comp,
    LinearMap.comp_apply, extDeriv_extendMulRight c' c'', LinearMap.add_apply, map_sub]
  abel

/-! ### Degrees -/

/-- The exterior covariant derivative raises the exterior degree by one. -/
theorem homExtDeriv_apply_mem_range_lTensor_exteriorPower (c : ModuleConnection d M)
    (c' : ModuleConnection d N) (hD : d.IsExtDeriv D) {n : ℕ}
    {φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω}
    (hφ : ∀ m, φ m ∈ LinearMap.range ((⋀[A]^n Ω).subtype.lTensor N)) (m : M) :
    c.homExtDeriv c' hD φ m ∈ LinearMap.range ((⋀[A]^(n + 1) Ω).subtype.lTensor N) := by
  have h : (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ =
      (-1 : A) ^ n • φ :=
    LinearMap.ext fun m ↦ ExteriorAlgebra.involute_lTensor_of_mem_range_lTensor_exteriorPower (hφ m)
  rw [homExtDeriv_apply, h, map_smul, LinearMap.smul_apply]
  exact sub_mem (c'.extDeriv_mem_range_lTensor_exteriorPower hD (hφ m)) (Submodule.smul_mem _ _
    (ExteriorAlgebra.extendMulRight_mem_range_lTensor_exteriorPower hφ
      (ExteriorAlgebra.lTensor_ι_mem_range_lTensor_exteriorPower (c m))))

/-- In degree zero, the exterior covariant derivative of `f : M → N` is the one-form
`m ↦ ∇' (f m) - (f ⊗ 1) (∇m)` with values in `Hom(M, N)`. -/
@[simp]
theorem homExtDeriv_flip_mk_one_comp_apply (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (hD : d.IsExtDeriv D) (f : M →ₗ[A] N) (m : M) :
    c.homExtDeriv c' hD ((TensorProduct.mk A N (ExteriorAlgebra A Ω)).flip 1 ∘ₗ f) m =
      (ExteriorAlgebra.ι A).lTensor N (c' (f m) - f.rTensor Ω (c m)) := by
  have h : (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ
      (TensorProduct.mk A N (ExteriorAlgebra A Ω)).flip 1 ∘ₗ f =
        (TensorProduct.mk A N (ExteriorAlgebra A Ω)).flip 1 ∘ₗ f := by
    ext
    simp
  rw [homExtDeriv_apply, h, LinearMap.extendMulRight_flip_mk_one_comp, map_sub,
    LinearMap.lTensor_rTensor_comm, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, extDeriv_tmul_one]

/-- A linear map is closed for the exterior covariant derivative exactly when it is horizontal. -/
@[simp]
theorem homExtDeriv_flip_mk_one_comp_eq_zero_iff (c : ModuleConnection d M)
    (c' : ModuleConnection d N) (hD : d.IsExtDeriv D) (f : M →ₗ[A] N) :
    c.homExtDeriv c' hD ((TensorProduct.mk A N (ExteriorAlgebra A Ω)).flip 1 ∘ₗ f) = 0 ↔
      c.IsHorizontal c' f := by
  simp only [LinearMap.ext_iff, homExtDeriv_flip_mk_one_comp_apply, LinearMap.zero_apply,
    map_eq_zero_iff _ ExteriorAlgebra.lTensor_ι_injective, sub_eq_zero, isHorizontal_iff]

/-! ### The square of the exterior covariant derivative -/

/-- **The square of the exterior covariant derivative**: `d∇ (d∇ φ) = K' ∧ φ - φ ∧ K`, where `K` and
`K'` are the curvatures of the connections on `M` and `N`. -/
theorem homExtDeriv_homExtDeriv {M : Type*} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (hD : d.IsExtDeriv D)
    (φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) :
    c.homExtDeriv c' hD (c.homExtDeriv c' hD φ) =
      extendMulRight (c'.curvature hD) ∘ₗ φ - extendMulRight φ ∘ₗ c.curvature hD := by
  have h : (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ
      (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ = φ :=
    LinearMap.ext fun m ↦ by simp
  ext m
  rw [homExtDeriv_apply, homExtDeriv_apply, map_sub, extDeriv_extDeriv,
    extDeriv_extendMulRight c c', h, homExtDeriv_involute, ← curvature_apply]
  simp only [map_neg, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  abel

/-- For integrable connections the exterior covariant derivative squares to zero. -/
theorem IsIntegrable.homExtDeriv_homExtDeriv {M : Type*} [AddCommGroup M] [Module A M]
    [Module R M] [IsScalarTower R A M]
    {c : ModuleConnection d M} {c' : ModuleConnection d N} {hD : d.IsExtDeriv D}
    (hc : c.IsIntegrable hD) (hc' : c'.IsIntegrable hD)
    (φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) :
    c.homExtDeriv c' hD (c.homExtDeriv c' hD φ) = 0 := by
  rw [isIntegrable_iff_curvature_eq_zero] at hc hc'
  rw [ModuleConnection.homExtDeriv_homExtDeriv, hc, hc', map_zero, LinearMap.zero_comp,
    LinearMap.comp_zero, sub_zero]

/-! ### Functoriality and change of connection -/

/-- The exterior covariant derivative commutes with composition on the left with a horizontal map
`g : N → P`. -/
theorem IsHorizontal.homExtDeriv_rTensor_comp {c' : ModuleConnection d N}
    {c'' : ModuleConnection d P} {g : N →ₗ[A] P} (hg : c'.IsHorizontal c'' g)
    (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) :
    c.homExtDeriv c'' hD (g.rTensor (ExteriorAlgebra A Ω) ∘ₗ φ) =
      g.rTensor (ExteriorAlgebra A Ω) ∘ₗ c.homExtDeriv c' hD φ := by
  have h : (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor P ∘ₗ
      g.rTensor (ExteriorAlgebra A Ω) ∘ₗ φ = g.rTensor (ExteriorAlgebra A Ω) ∘ₗ
        (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ := by
    ext m
    simp [LinearMap.lTensor_rTensor_comm]
  ext m
  simp only [homExtDeriv_apply, h, LinearMap.extendMulRight_rTensor_comp, LinearMap.comp_apply,
    hg.rTensor_extDeriv, map_sub]

/-- The exterior covariant derivative commutes with composition on the right with a horizontal map
`f : L → M`. -/
theorem IsHorizontal.homExtDeriv_comp {L : Type*} [AddCommMonoid L] [Module A L]
    {b : ModuleConnection d L} {c : ModuleConnection d M} {f : L →ₗ[A] M}
    (hf : b.IsHorizontal c f) (c' : ModuleConnection d N) (hD : d.IsExtDeriv D)
    (φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) :
    b.homExtDeriv c' hD (φ ∘ₗ f) = c.homExtDeriv c' hD φ ∘ₗ f := by
  ext l
  simp only [homExtDeriv_apply, ← LinearMap.comp_assoc, LinearMap.extendMulRight_comp,
    LinearMap.comp_apply, (isHorizontal_iff b c f).mp hf l, LinearMap.lTensor_rTensor_comm]

/-- Twisting the connections on `M` and `N` by one-forms `θ` and `θ'` with values in `End M` and
`End N` changes the exterior covariant derivative of `φ` by `θ' ∧ φ - (-1) ^ |φ| φ ∧ θ`. -/
theorem homExtDeriv_addLinearMap (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (hD : d.IsExtDeriv D) (θ : M →ₗ[A] M ⊗[A] Ω) (θ' : N →ₗ[A] N ⊗[A] Ω)
    (φ : M →ₗ[A] N ⊗[A] ExteriorAlgebra A Ω) :
    (c.addLinearMap θ).homExtDeriv (c'.addLinearMap θ') hD φ = c.homExtDeriv c' hD φ +
      (extendMulRight ((ExteriorAlgebra.ι A).lTensor N ∘ₗ θ') ∘ₗ φ -
        extendMulRight ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor N ∘ₗ φ) ∘ₗ
          (ExteriorAlgebra.ι A).lTensor M ∘ₗ θ) := by
  ext m
  simp only [homExtDeriv_apply, extDeriv_addLinearMap, addLinearMap_apply, map_add,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  abel

/-! ### Comparison with the Hom connection -/

/-- **The exterior covariant derivative is the exterior derivative of the Hom connection.** For `M`
finitely generated and projective, `Hom(M, N) ⊗ ⋀Ω → Hom(M, N ⊗ ⋀Ω)` carries the exterior derivative
of the connection `c.hom c'` on `Hom(M, N)` to `c.homExtDeriv c' hD`. -/
@[simp]
theorem rTensorHomToHomRTensor_extDeriv_hom [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection d M) (c' : ModuleConnection d N) (hD : d.IsExtDeriv D)
    (x : (M →ₗ[A] N) ⊗[A] ExteriorAlgebra A Ω) :
    rTensorHomToHomRTensor (.id A) M N (ExteriorAlgebra A Ω) ((c.hom c').extDeriv hD x) =
      c.homExtDeriv c' hD (rTensorHomToHomRTensor (.id A) M N (ExteriorAlgebra A Ω) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f ξ =>
    have h : rTensorHomToHomRTensor (.id A) M N (ExteriorAlgebra A Ω) (f ⊗ₜ ξ) =
        (LinearMap.mulRight A ξ).lTensor N ∘ₗ
          (TensorProduct.mk A N (ExteriorAlgebra A Ω)).flip 1 ∘ₗ f := by
      ext m
      simp
    ext m
    simp [h, homExtDeriv_mulRight]
  | add x y hx hy => simp only [map_add, hx, hy]

end TauCeti.ModuleConnection
