/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Basic
public import TauCeti.RingTheory.Derivation.ExtDeriv
public import TauCeti.RingTheory.TensorProduct.MulRight

import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.ModuleValued
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# The de Rham complex of a module with connection

Let `d : A → Ω` be a derivation of a commutative `R`-algebra `A`, and let `D` be an exterior
derivative on `⋀Ω = ExteriorAlgebra A Ω` extending it (`Derivation.IsExtDeriv`), such as the
algebraic exterior derivative on Kähler forms or the exterior derivative on the universally finite
forms of a dagger algebra. A connection `∇ : M → M ⊗ Ω` on an `A`-module `M` extends to the
`R`-linear map

`d∇ : M ⊗ ⋀Ω → M ⊗ ⋀Ω`, `d∇ (m ⊗ ξ) = ∇m ∧ ξ + m ⊗ D ξ`

(`TauCeti.ModuleConnection.extDeriv`), which raises the exterior degree by one and satisfies the
graded Leibniz rule for right multiplication by forms. The forms stand on the right of the
sections, matching the values `M ⊗ Ω` of `TauCeti.ModuleConnection`; under the exchange
`ω ⊗ m ↦ m ⊗ ω` this is the differential `ω ⊗ m ↦ D ω ⊗ m + (-1) ^ j ω ∧ ∇m` of forms of degree
`j` written on the left.

The *curvature* of `∇` is `K = d∇ ∘ ∇ : M → M ⊗ ⋀²Ω`. It is `A`-linear, and
`d∇ (d∇ (m ⊗ ξ)) = K m ∧ ξ`. So `d∇` squares to zero exactly when the curvature vanishes, that is,
when `∇` is *integrable*; then `(M ⊗ ⋀•Ω, d∇)` is the de Rham complex of `(M, ∇)`. The connection
`d` on `A` itself is integrable, and its exterior derivative is `D`.

A descending filtration `F` of `M` satisfies *Griffiths transversality* when
`∇ (F j) ⊆ F (j - 1) ⊗ Ω`. Then the forms `F (-n) ⊗ ⋀ⁿΩ` of degree `n` form a subcomplex: `d∇`
maps them into `F (-(n + 1)) ⊗ ⋀ⁿ⁺¹Ω`. This is the filtered de Rham complex
`n ↦ ⋀ⁿΩ ⊗ F⁻ⁿ M` through which filtered modules with integrable connection, such as the de Rham
realizations of filtered Frobenius modules with connection, contribute to syntomic cohomology.

Maps of de Rham complexes come from horizontal maps. More generally, let `g : A → B` be a ring
homomorphism, `φ : Ω → Ω'` a `g`-semilinear map of one-forms whose induced map of forms
`ExteriorAlgebra.semilinearMap φ` intertwines the exterior derivatives, and `f : M → N` a
`g`-semilinear map horizontal along `φ`. Then `m ⊗ ξ ↦ f m ⊗ semilinearMap φ ξ` intertwines the
exterior derivatives of the connections, and it carries the filtered forms `F (-n) ⊗ ⋀ⁿΩ` into
`F' (-n) ⊗ ⋀ⁿΩ'` when `f` carries `F j` into `F' j`
(`ExteriorAlgebra.map_semilinearMapLinear_mem_range`). For `g` a Frobenius lift this says
that a horizontal Frobenius structure acts on the de Rham complex; for `g` the map from an algebra
to its weak completion, that a horizontal comparison map carries algebraic forms to overconvergent
forms.

## Main definitions

* `TauCeti.ModuleConnection.extDeriv c hD`: the exterior derivative `d∇` of a connection `c`.
* `TauCeti.ModuleConnection.curvature c hD`: the curvature `d∇ ∘ ∇`, an `A`-linear map.
* `TauCeti.ModuleConnection.IsIntegrable c hD`: the curvature vanishes.
* `TauCeti.ModuleConnection.IsGriffithsTransversal c F`: `∇ (F j) ⊆ F (j - 1) ⊗ Ω`.

## Main results

* `TauCeti.ModuleConnection.extDeriv_mulRight`: the graded Leibniz rule for `d∇`.
* `TauCeti.ModuleConnection.extDeriv_extDeriv_tmul`: `d∇ (d∇ (m ⊗ ξ)) = K m ∧ ξ`.
* `TauCeti.ModuleConnection.extDeriv_extDeriv`: the same for all `M`-valued forms, `d∇ (d∇ x)` being
  the wedge product `LinearMap.extendMulRight K x` of `K` with `x`.
* `TauCeti.ModuleConnection.extDeriv_addLinearMap`: `d∇` for the twist of a connection by an
  `End M`-valued one-form.
* `TauCeti.ModuleConnection.extDeriv_comp_extDeriv_eq_zero_iff`: `d∇` squares to zero if and
  only if the connection is integrable.
* `TauCeti.ModuleConnection.isIntegrable_of_span_eq_top`: a connection whose horizontal sections
  span the module is integrable.
* `TauCeti.ModuleConnection.extDeriv_mem_range_lTensor_exteriorPower`: `d∇` raises the exterior
  degree by one.
* `TauCeti.ModuleConnection.curvature_mem_range_lTensor_exteriorPower`: the curvature takes values
  in forms of degree two.
* `TauCeti.ModuleConnection.isGriffithsTransversal_of_horizontal`: a descending filtration by
  horizontal submodules satisfies Griffiths transversality.
* `TauCeti.ModuleConnection.extDeriv_mem_range_map_of_isGriffithsTransversal`: under Griffiths
  transversality, the forms `F (-n) ⊗ ⋀ⁿΩ` form a subcomplex.
* `TauCeti.ModuleConnection.IsSemilinearHorizontal.map_extDeriv`: semilinear horizontal maps
  commute with the exterior derivatives.
* `TauCeti.ModuleConnection.IsHorizontal.rTensor_extDeriv`: horizontal maps commute with the
  exterior derivatives, and hence with the curvatures.
* `TauCeti.ModuleConnection.lid_extDeriv_moduleConnection`,
  `TauCeti.ModuleConnection.isIntegrable_moduleConnection`: the connection `d` on `A` has
  exterior derivative `D` and is integrable.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970),
  (1.0) and (1.2). <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
* M. Asakura and K. Miyatani, *Milnor K-theory, F-isocrystals and syntomic regulators*,
  arXiv:2007.14255, Definition 2.1 and (2.2).
-/

public section

open TensorProduct CliffordAlgebra

namespace TauCeti.ModuleConnection

variable {R A Ω M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}

/-- The value `∇m ∧ ξ + m ⊗ D ξ` of the exterior derivative of `c` on `m ⊗ ξ`. -/
private def extDerivPair (c : ModuleConnection d M)
    (D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω) :
    M →+ ExteriorAlgebra A Ω →+ M ⊗[A] ExteriorAlgebra A Ω where
  toFun m :=
    { toFun := fun ξ ↦
        (LinearMap.mulRight A ξ).lTensor M ((ExteriorAlgebra.ι A).lTensor M (c m)) + m ⊗ₜ D ξ
      map_zero' := by simp
      map_add' := fun ξ η ↦ by
        rw [LinearMap.mulRight_add, LinearMap.lTensor_add, LinearMap.add_apply, map_add, tmul_add]
        abel }
  map_zero' := by ext; simp
  map_add' m m' := by
    ext
    simp only [map_add, add_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_apply]
    abel

private theorem extDerivPair_apply (c : ModuleConnection d M) (m : M) (ξ : ExteriorAlgebra A Ω) :
    extDerivPair c D m ξ =
      (LinearMap.mulRight A ξ).lTensor M ((ExteriorAlgebra.ι A).lTensor M (c m)) + m ⊗ₜ D ξ :=
  (rfl)

/-- The pairing `extDerivPair` is balanced over `A`, by the Leibniz rules of `∇` and `D`. -/
private theorem extDerivPair_smul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (a : A) (m : M)
    (ξ : ExteriorAlgebra A Ω) : extDerivPair c D (a • m) ξ = extDerivPair c D m (a • ξ) := by
  rw [extDerivPair_apply, extDerivPair_apply, LinearMap.mulRight_smul]
  simp only [c.leibniz, map_add, LinearMap.map_smul_of_tower, hD.leibniz_smul,
    LinearMap.lTensor_smul, LinearMap.smul_apply, tmul_add, LinearMap.lTensor_tmul,
    LinearMap.mulRight_apply, smul_tmul', tmul_smul]
  abel

/-! ### Griffiths transversality -/

/-- A filtration `F` of `M`, usually descending, satisfies *Griffiths transversality* for the
connection `c` when `∇ (F j) ⊆ F (j - 1) ⊗ Ω`: the connection of a section of `F j` is a one-form
with coefficients in `F (j - 1)`. -/
def IsGriffithsTransversal (c : ModuleConnection d M) (F : ℤ → Submodule A M) : Prop :=
  ∀ j, ∀ m ∈ F j, c m ∈ LinearMap.range ((F (j - 1)).subtype.rTensor Ω)

omit [IsScalarTower R A Ω] in
theorem isGriffithsTransversal_iff (c : ModuleConnection d M) (F : ℤ → Submodule A M) :
    c.IsGriffithsTransversal F ↔
      ∀ j, ∀ m ∈ F j, c m ∈ LinearMap.range ((F (j - 1)).subtype.rTensor Ω) :=
  Iff.rfl

omit [IsScalarTower R A Ω] in
/-- Every connection is transversal to the constant filtration `F j = M`, whose filtered de Rham
complex is the whole de Rham complex `M ⊗ ⋀•Ω`. -/
theorem isGriffithsTransversal_top (c : ModuleConnection d M) :
    c.IsGriffithsTransversal fun _ ↦ ⊤ :=
  fun _ m _ ↦ LinearMap.rTensor_surjective Ω (g := (⊤ : Submodule A M).subtype)
    (fun x ↦ ⟨⟨x, Submodule.mem_top⟩, rfl⟩) (c m)

omit [IsScalarTower R A Ω] in
/-- Every connection is transversal to the filtration that is `M` up to `k` and `0` above `k`,
the filtration of the twist `O(-k)` of a module with connection. -/
theorem isGriffithsTransversal_ite (c : ModuleConnection d M) (k : ℤ) :
    c.IsGriffithsTransversal fun j ↦ if j ≤ k then ⊤ else ⊥ := by
  intro j m hm
  by_cases hj : j ≤ k
  · obtain ⟨z, hz⟩ := c.isGriffithsTransversal_top j m Submodule.mem_top
    have hle : (⊤ : Submodule A M) ≤ if j - 1 ≤ k then ⊤ else ⊥ := by simp [show j - 1 ≤ k by omega]
    refine ⟨(Submodule.inclusion hle).rTensor Ω z, ?_⟩
    rw [← hz, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion]
  · simp only [hj, ite_false, Submodule.mem_bot] at hm
    rw [hm, map_zero]
    exact zero_mem _

omit [IsScalarTower R A Ω] in
/-- A descending filtration whose steps are all horizontal satisfies Griffiths transversality. -/
theorem isGriffithsTransversal_of_horizontal (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hF : Antitone F)
    (hhoriz : ∀ i, ∀ m ∈ F i, c m ∈ LinearMap.range ((F i).subtype.rTensor Ω)) :
    c.IsGriffithsTransversal F := by
  intro i m hm
  exact TensorProduct.range_map_mono
    (by simpa only [Submodule.range_subtype] using hF (by omega : i - 1 ≤ i)) le_rfl
    (hhoriz i m hm)

variable [Module R M] [IsScalarTower R A M]

/-- The *exterior derivative* `d∇ : M ⊗ ⋀Ω → M ⊗ ⋀Ω` of a connection `∇` with respect to an
exterior derivative `D` extending `d`, determined by `d∇ (m ⊗ ξ) = ∇m ∧ ξ + m ⊗ D ξ`
(`TauCeti.ModuleConnection.extDeriv_tmul`). It is `R`-linear but not `A`-linear. -/
def extDeriv (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    M ⊗[A] ExteriorAlgebra A Ω →ₗ[R] M ⊗[A] ExteriorAlgebra A Ω where
  toFun := liftAddHom (extDerivPair c D) fun a m ξ ↦ extDerivPair_smul c hD a m ξ
  map_add' := map_add _
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | tmul m ξ =>
      simp only [smul_tmul', liftAddHom_tmul, extDerivPair_apply, RingHom.id_apply, smul_add,
        c.map_smul_of_tower, LinearMap.map_smul_of_tower]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The exterior derivative of a connection on `m ⊗ ξ` is `∇m ∧ ξ + m ⊗ D ξ`. -/
@[simp]
theorem extDeriv_tmul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M)
    (ξ : ExteriorAlgebra A Ω) :
    c.extDeriv hD (m ⊗ₜ ξ) =
      (LinearMap.mulRight A ξ).lTensor M ((ExteriorAlgebra.ι A).lTensor M (c m)) + m ⊗ₜ D ξ :=
  (liftAddHom_tmul _ (extDerivPair_smul c hD) m ξ).trans (extDerivPair_apply c m ξ)

/-- In degree zero the exterior derivative of a connection is the connection itself. -/
theorem extDeriv_tmul_one (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M) :
    c.extDeriv hD (m ⊗ₜ 1) = (ExteriorAlgebra.ι A).lTensor M (c m) := by
  rw [extDeriv_tmul, hD.map_one_eq_zero, tmul_zero, add_zero, LinearMap.mulRight_one,
    LinearMap.lTensor_id, LinearMap.id_apply]

/-- **The graded Leibniz rule** for the exterior derivative of a connection:
`d∇ (x ∧ ξ) = d∇ x ∧ ξ + (-1) ^ |x| x ∧ D ξ`, the sign given by the grade involution. -/
theorem extDeriv_mulRight (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (x : M ⊗[A] ExteriorAlgebra A Ω) (ξ : ExteriorAlgebra A Ω) :
    c.extDeriv hD ((LinearMap.mulRight A ξ).lTensor M x) =
      (LinearMap.mulRight A ξ).lTensor M (c.extDeriv hD x) +
        (LinearMap.mulRight A (D ξ)).lTensor M
          ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m η =>
    simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply, extDeriv_tmul, hD.leibniz_involute,
      LinearMap.mulRight_mul, LinearMap.lTensor_comp, LinearMap.comp_apply, map_add, tmul_add,
      AlgHom.toLinearMap_apply]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]; abel

/-- The Leibniz rule for multiplication by a function: `d∇ (a • x) = a • d∇ x + (-1) ^ |x| x ∧ da`.
-/
theorem extDeriv_smul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (a : A)
    (x : M ⊗[A] ExteriorAlgebra A Ω) :
    c.extDeriv hD (a • x) =
      a • c.extDeriv hD x +
        (LinearMap.mulRight A (ExteriorAlgebra.ι A (d a))).lTensor M
          ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor M x) := by
  -- Multiplication by `a` is right multiplication by the central element `algebraMap A _ a`.
  have h (y : M ⊗[A] ExteriorAlgebra A Ω) :
      a • y = (LinearMap.mulRight A (algebraMap A (ExteriorAlgebra A Ω) a)).lTensor M y := by
    rw [Algebra.mulRight_algebraMap, LinearMap.lTensor_smul, LinearMap.lTensor_id,
      LinearMap.smul_apply, LinearMap.id_apply]
  rw [h, extDeriv_mulRight, hD.map_algebraMap_eq_ι, ← h]

/-- The exterior derivative of a connection anticommutes with the grade involution, since it raises
the exterior degree by one. -/
theorem extDeriv_involute (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (x : M ⊗[A] ExteriorAlgebra A Ω) :
    c.extDeriv hD ((involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor M x) =
      -(involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor M (c.extDeriv hD x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m ξ =>
    have hξ : D (involute (Q := (0 : QuadraticForm A Ω)) ξ) =
        -involute (Q := (0 : QuadraticForm A Ω)) (D ξ) := by
      simpa using ExteriorAlgebra.map_involute_of_map_mem_exteriorPower D 1
        hD.map_mem_exteriorPower ξ
    -- The grade involution is multiplicative and is `-1` on the one-form `∇m`.
    have hm := LinearMap.lTensor_extendMulRight
      (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap (by simp)
      ((ExteriorAlgebra.ι A).lTensor M) (c m ⊗ₜ ξ)
    simp only [LinearMap.extendMulRight_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      ExteriorAlgebra.involute_lTensor_ι_lTensor, map_neg, AlgHom.toLinearMap_apply] at hm
    simp only [LinearMap.lTensor_tmul, extDeriv_tmul, map_add, hm, AlgHom.toLinearMap_apply, hξ,
      tmul_neg, neg_add, neg_neg]
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]

/-- Twisting a connection by an `End M`-valued one-form `θ` adds the wedge product with `θ` to its
exterior derivative. -/
theorem extDeriv_addLinearMap (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (θ : M →ₗ[A] M ⊗[A] Ω) (x : M ⊗[A] ExteriorAlgebra A Ω) :
    (c.addLinearMap θ).extDeriv hD x = c.extDeriv hD x +
      LinearMap.extendMulRight ((ExteriorAlgebra.ι A).lTensor M ∘ₗ θ) x := by
  induction x using TensorProduct.inductionOn with
  | tmul m ξ =>
    simp only [extDeriv_tmul, addLinearMap_apply, map_add, LinearMap.extendMulRight_tmul,
      LinearMap.comp_apply]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]; abel

/-- The *curvature* `K = d∇ ∘ ∇ : M → M ⊗ ⋀Ω` of a connection, which takes values in forms of
degree two. Unlike `∇` and `d∇`, it is `A`-linear. -/
def curvature (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    M →ₗ[A] M ⊗[A] ExteriorAlgebra A Ω where
  toFun m := c.extDeriv hD ((ExteriorAlgebra.ι A).lTensor M (c m))
  map_add' m m' := by simp only [map_add]
  map_smul' a m := by
    -- `d∇ (a • ∇m) = a • K m - ∇m ∧ da` cancels against `d∇ (m ⊗ da) = ∇m ∧ da`.
    simp only [c.leibniz, map_add, LinearMap.map_smul, extDeriv_smul,
      ExteriorAlgebra.involute_lTensor_ι_lTensor, LinearMap.lTensor_tmul, extDeriv_tmul,
      hD.map_ι_d, tmul_zero, add_zero, map_neg, RingHom.id_apply]
    abel

theorem curvature_apply (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M) :
    c.curvature hD m = c.extDeriv hD ((ExteriorAlgebra.ι A).lTensor M (c m)) :=
  (rfl)

/-- The curvature of a connection is `d∇ ∘ d∇` on sections: `K m = d∇ (d∇ (m ⊗ 1))`. -/
theorem curvature_eq_extDeriv_extDeriv_tmul_one (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (m : M) : c.curvature hD m = c.extDeriv hD (c.extDeriv hD (m ⊗ₜ 1)) := by
  rw [extDeriv_tmul_one, curvature_apply]

/-- **The square of the exterior derivative of a connection is its curvature**:
`d∇ (d∇ (m ⊗ ξ)) = K m ∧ ξ`. -/
theorem extDeriv_extDeriv_tmul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M)
    (ξ : ExteriorAlgebra A Ω) :
    c.extDeriv hD (c.extDeriv hD (m ⊗ₜ ξ)) =
      (LinearMap.mulRight A ξ).lTensor M (c.curvature hD m) := by
  simp only [extDeriv_tmul, map_add, extDeriv_mulRight,
    ExteriorAlgebra.involute_lTensor_ι_lTensor, hD.sq_zero, tmul_zero, add_zero, map_neg,
    curvature_apply]
  abel

/-- **The square of the exterior derivative of a connection is the wedge product with its
curvature**, for every `M`-valued form `x`: `d∇ (d∇ x) = K ∧ x`. -/
theorem extDeriv_extDeriv (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (x : M ⊗[A] ExteriorAlgebra A Ω) :
    c.extDeriv hD (c.extDeriv hD x) = LinearMap.extendMulRight (c.curvature hD) x := by
  induction x using TensorProduct.inductionOn with
  | tmul m ξ => rw [extDeriv_extDeriv_tmul, LinearMap.extendMulRight_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A connection is *integrable* when its curvature vanishes. -/
def IsIntegrable (c : ModuleConnection d M) (hD : d.IsExtDeriv D) : Prop :=
  c.curvature hD = 0

/-- A connection is integrable exactly when its curvature is zero as a linear map. -/
theorem isIntegrable_iff_curvature_eq_zero (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    c.IsIntegrable hD ↔ c.curvature hD = 0 :=
  Iff.rfl

theorem isIntegrable_iff (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    c.IsIntegrable hD ↔ ∀ m, c.curvature hD m = 0 := by
  simp only [IsIntegrable, LinearMap.ext_iff, LinearMap.zero_apply]

/-- **The exterior derivative of a connection squares to zero exactly when the connection is
integrable.** Then `(M ⊗ ⋀•Ω, d∇)` is the de Rham complex of `(M, ∇)`. -/
theorem extDeriv_comp_extDeriv_eq_zero_iff (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    c.extDeriv hD ∘ₗ c.extDeriv hD = 0 ↔ c.IsIntegrable hD := by
  refine ⟨fun h ↦ LinearMap.ext fun m ↦ ?_, fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  · rw [curvature_eq_extDeriv_extDeriv_tmul_one, ← LinearMap.comp_apply, h, LinearMap.zero_apply,
      LinearMap.zero_apply]
  · rw [LinearMap.comp_apply, extDeriv_extDeriv, h, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply]

/-- For an integrable connection the exterior derivative squares to zero. -/
theorem IsIntegrable.extDeriv_extDeriv {c : ModuleConnection d M} {hD : d.IsExtDeriv D}
    (hc : c.IsIntegrable hD) (x : M ⊗[A] ExteriorAlgebra A Ω) :
    c.extDeriv hD (c.extDeriv hD x) = 0 :=
  LinearMap.congr_fun ((extDeriv_comp_extDeriv_eq_zero_iff c hD).mpr hc) x

/-! ### Exterior degree and the filtered de Rham complex -/

/-- The exterior derivative of a connection raises the exterior degree by one: it maps the image
of `M ⊗ ⋀ⁿΩ` into the image of `M ⊗ ⋀ⁿ⁺¹Ω`. -/
theorem extDeriv_mem_range_lTensor_exteriorPower (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    {n : ℕ} {x : M ⊗[A] ExteriorAlgebra A Ω}
    (hx : x ∈ LinearMap.range ((⋀[A]^n Ω).subtype.lTensor M)) :
    c.extDeriv hD x ∈ LinearMap.range ((⋀[A]^(n + 1) Ω).subtype.lTensor M) := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.inductionOn with
  | tmul m ξ =>
    rw [LinearMap.lTensor_tmul, extDeriv_tmul, LinearMap.lTensor_def]
    refine add_mem
      (ExteriorAlgebra.mulRight_lTensor_ι_lTensor_mem_range LinearMap.id (by simp) ξ.property) ?_
    exact ⟨m ⊗ₜ ⟨_, hD.map_mem_exteriorPower ξ.property⟩, by simp⟩
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

/-- The curvature of a connection takes values in forms of degree two. -/
theorem curvature_mem_range_lTensor_exteriorPower (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (m : M) : c.curvature hD m ∈ LinearMap.range ((⋀[A]^2 Ω).subtype.lTensor M) := by
  rw [curvature_apply]
  exact extDeriv_mem_range_lTensor_exteriorPower c hD (n := 1)
    (ExteriorAlgebra.lTensor_ι_mem_range_lTensor_exteriorPower (c m))

/-- **The filtered de Rham complex**: if `F` is a descending filtration satisfying Griffiths
transversality, the exterior derivative maps the forms `F (-n) ⊗ ⋀ⁿΩ` of degree `n` into the forms
`F (-(n + 1)) ⊗ ⋀ⁿ⁺¹Ω` of degree `n + 1`. -/
theorem extDeriv_mem_range_map_of_isGriffithsTransversal (c : ModuleConnection d M)
    (hD : d.IsExtDeriv D) {F : ℤ → Submodule A M} (hF : Antitone F)
    (hc : c.IsGriffithsTransversal F) {n : ℕ} {x : M ⊗[A] ExteriorAlgebra A Ω}
    (hx : x ∈ LinearMap.range (TensorProduct.map (F (-n)).subtype (⋀[A]^n Ω).subtype)) :
    c.extDeriv hD x ∈
      LinearMap.range (TensorProduct.map (F (-(n + 1))).subtype (⋀[A]^(n + 1) Ω).subtype) := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.inductionOn with
  | tmul m ξ =>
    have hm := hc (-n) m m.property
    rw [show -(n : ℤ) - 1 = -(n + 1) by ring] at hm
    rw [TensorProduct.map_tmul, extDeriv_tmul]
    refine add_mem (ExteriorAlgebra.mulRight_lTensor_ι_lTensor_mem_range _ hm ξ.property) ?_
    exact ⟨⟨m, hF (by omega) m.property⟩ ⊗ₜ ⟨_, hD.map_mem_exteriorPower ξ.property⟩, by simp⟩
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

/-! ### Horizontal maps -/

section Semilinear

variable {S B Ω' Q : Type*} [CommRing S] [CommRing B] [Algebra S B]
  [AddCommGroup Ω'] [Module B Ω'] [Module S Ω'] [IsScalarTower S B Ω']
  [AddCommGroup Q] [Module B Q] [Module S Q] [IsScalarTower S B Q]
  {d' : Derivation S B Ω'} {D' : ExteriorAlgebra B Ω' →ₗ[S] ExteriorAlgebra B Ω'} {g : A →+* B}

/-- **Semilinear horizontal maps commute with the exterior derivatives.** Let `f : M → Q` be
horizontal along a `g`-semilinear map of one-forms `φ`, and suppose that the induced map of forms
`ExteriorAlgebra.semilinearMap φ` intertwines the exterior derivatives `D` and `D'` (see
`Derivation.IsExtDeriv.apply_semilinearMap`). Then `m ⊗ ξ ↦ f m ⊗ semilinearMap φ ξ` intertwines
`d∇` and `d∇'`. Applied to a Frobenius structure, semilinear over a Frobenius lift, this makes
the Frobenius a map of de Rham complexes. -/
theorem IsSemilinearHorizontal.map_extDeriv {c : ModuleConnection d M}
    {c' : ModuleConnection d' Q} {φ : Ω →ₛₗ[g] Ω'} {f : M →ₛₗ[g] Q}
    (hf : c.IsSemilinearHorizontal c' φ f) (hD : d.IsExtDeriv D) (hD' : d'.IsExtDeriv D')
    (hφD : ∀ ξ, D' (ExteriorAlgebra.semilinearMap φ ξ) = ExteriorAlgebra.semilinearMap φ (D ξ))
    (x : M ⊗[A] ExteriorAlgebra A Ω) :
    TensorProduct.map f (ExteriorAlgebra.semilinearMapLinear φ) (c.extDeriv hD x) =
      c'.extDeriv hD' (TensorProduct.map f (ExteriorAlgebra.semilinearMapLinear φ) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m ξ =>
    simp only [extDeriv_tmul, map_add, TensorProduct.map_tmul,
      ExteriorAlgebra.map_semilinearMapLinear_mulRight_lTensor_ι_lTensor,
      ExteriorAlgebra.semilinearMapLinear_apply, hφD]
    rw [(isSemilinearHorizontal_iff c c' φ f).mp hf m]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Semilinear horizontal maps commute with curvature** when the induced map of exterior
algebras intertwines the exterior derivatives. -/
theorem IsSemilinearHorizontal.map_curvature {c : ModuleConnection d M}
    {c' : ModuleConnection d' Q} {φ : Ω →ₛₗ[g] Ω'} {f : M →ₛₗ[g] Q}
    (hf : c.IsSemilinearHorizontal c' φ f) (hD : d.IsExtDeriv D) (hD' : d'.IsExtDeriv D')
    (hφD : ∀ ξ, D' (ExteriorAlgebra.semilinearMap φ ξ) = ExteriorAlgebra.semilinearMap φ (D ξ))
    (m : M) :
    TensorProduct.map f (ExteriorAlgebra.semilinearMapLinear φ) (c.curvature hD m) =
      c'.curvature hD' (f m) := by
  rw [curvature_eq_extDeriv_extDeriv_tmul_one, curvature_eq_extDeriv_extDeriv_tmul_one,
    hf.map_extDeriv hD hD' hφD, hf.map_extDeriv hD hD' hφD]
  simp

end Semilinear

variable [Module R N] [IsScalarTower R A N]

/-- Horizontal maps commute with the exterior derivatives of the connections. -/
theorem IsHorizontal.rTensor_extDeriv {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hD : d.IsExtDeriv D)
    (x : M ⊗[A] ExteriorAlgebra A Ω) :
    f.rTensor (ExteriorAlgebra A Ω) (c.extDeriv hD x) =
      c'.extDeriv hD (f.rTensor (ExteriorAlgebra A Ω) x) := by
  have h := ((isSemilinearHorizontal_id_iff c c' f).mpr hf).map_extDeriv hD hD (by simp) x
  rwa [ExteriorAlgebra.semilinearMapLinear_id, ← LinearMap.rTensor_def] at h

/-- Horizontal maps commute with the curvatures of the connections. -/
theorem IsHorizontal.rTensor_curvature {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hD : d.IsExtDeriv D) (m : M) :
    f.rTensor (ExteriorAlgebra A Ω) (c.curvature hD m) = c'.curvature hD (f m) := by
  rw [curvature_apply, hf.rTensor_extDeriv, curvature_apply, (isHorizontal_iff c c' f).mp hf m,
    LinearMap.lTensor_rTensor_comm]

/-! ### The connection `d` on `A` -/

/-- Under `A ⊗ ⋀Ω ≃ ⋀Ω`, the exterior derivative of the connection `d` on `A` is `D`. -/
theorem lid_extDeriv_moduleConnection (hD : d.IsExtDeriv D) (x : A ⊗[A] ExteriorAlgebra A Ω) :
    TensorProduct.lid A (ExteriorAlgebra A Ω) (d.moduleConnection.extDeriv hD x) =
      D (TensorProduct.lid A (ExteriorAlgebra A Ω) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a ξ => simp [hD.leibniz_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The connection `d` on `A` is integrable. -/
theorem isIntegrable_moduleConnection (hD : d.IsExtDeriv D) :
    d.moduleConnection.IsIntegrable hD := by
  rw [isIntegrable_iff]
  intro a
  simp [curvature_apply, hD.map_ι_d]

/-- A connection whose horizontal sections span the module is integrable. -/
theorem isIntegrable_of_span_eq_top {c : ModuleConnection d M} (hD : d.IsExtDeriv D)
    (h : Submodule.span A {m : M | c m = 0} = ⊤) : c.IsIntegrable hD :=
  (isIntegrable_iff c hD).mpr <| LinearMap.congr_fun
    (show c.curvature hD = 0 from LinearMap.ext_on h fun m hm ↦ by
      rw [c.curvature_apply, hm, map_zero, map_zero, LinearMap.zero_apply])

/-- The curvature of `d.rankOneConnection ω` with respect to an exterior derivative `D` extending
`d` sends `a` to `a ⊗ₜ D (ι A ω)`. -/
@[simp]
theorem curvature_rankOneConnection (hD : d.IsExtDeriv D) (ω : Ω) (a : A) :
    (d.rankOneConnection ω).curvature hD a = a ⊗ₜ[A] D (ExteriorAlgebra.ι A ω) := by
  have hanti :
      ExteriorAlgebra.ι A ω * ExteriorAlgebra.ι A (d a) =
        -(ExteriorAlgebra.ι A (d a) * ExteriorAlgebra.ι A ω) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  simp only [curvature_apply, Derivation.rankOneConnection_apply, map_add, LinearMap.lTensor_tmul,
    extDeriv_tmul, LinearMap.mulRight_apply, hD.map_ι_d, Derivation.map_one_eq_zero,
    ExteriorAlgebra.ι_sq_zero, TensorProduct.tmul_zero, add_zero, zero_add, hanti,
    TensorProduct.tmul_neg, neg_add_cancel_left]

/-- The rank-one connection `d.rankOneConnection ω` is integrable for `hD` if and only if `ω` is
closed (`D (ι A ω) = 0`). -/
@[simp]
theorem isIntegrable_rankOneConnection_iff (hD : d.IsExtDeriv D) (ω : Ω) :
    (d.rankOneConnection ω).IsIntegrable hD ↔ D (ExteriorAlgebra.ι A ω) = 0 := by
  rw [isIntegrable_iff]
  constructor
  · intro h
    have h1 := h 1
    rw [curvature_rankOneConnection] at h1
    simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using
      congrArg (TensorProduct.lid A (ExteriorAlgebra A Ω)) h1
  · intro h a
    rw [curvature_rankOneConnection, h, TensorProduct.tmul_zero]

end TauCeti.ModuleConnection
