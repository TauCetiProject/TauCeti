/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Basic
public import TauCeti.RingTheory.Derivation.ExtDeriv

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The de Rham complex of a module with connection

Let `d : A → Ω` be a derivation of a commutative `R`-algebra `A`, and let `D` be an exterior
derivative on `⋀Ω = ExteriorAlgebra A Ω` extending it (`Derivation.IsExtDeriv`), such as the
algebraic exterior derivative on Kähler forms or the exterior derivative on the universally finite
forms of a dagger algebra. A connection `∇ : M → M ⊗ Ω` on an `A`-module `M` extends uniquely to
the `R`-linear map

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

## Main definitions

* `TauCeti.ModuleConnection.extDeriv c hD`: the exterior derivative `d∇` of a connection `c`.
* `TauCeti.ModuleConnection.curvature c hD`: the curvature `d∇ ∘ ∇`, an `A`-linear map.
* `TauCeti.ModuleConnection.IsIntegrable c hD`: the curvature vanishes.
* `TauCeti.ModuleConnection.IsGriffithsTransversal c F`: `∇ (F j) ⊆ F (j - 1) ⊗ Ω`.

## Main results

* `TauCeti.ModuleConnection.extDeriv_mulRight`: the graded Leibniz rule for `d∇`.
* `TauCeti.ModuleConnection.extDeriv_extDeriv_tmul`: `d∇ (d∇ (m ⊗ ξ)) = K m ∧ ξ`.
* `TauCeti.ModuleConnection.extDeriv_comp_extDeriv_eq_zero_iff`: `d∇` squares to zero if and
  only if the connection is integrable.
* `TauCeti.ModuleConnection.extDeriv_mem_range_lTensor_exteriorPower`: `d∇` raises the exterior
  degree by one.
* `TauCeti.ModuleConnection.extDeriv_mem_range_map_of_isGriffithsTransversal`: under Griffiths
  transversality, the forms `F (-n) ⊗ ⋀ⁿΩ` form a subcomplex.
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
        rw [show LinearMap.mulRight A (ξ + η) = LinearMap.mulRight A ξ + LinearMap.mulRight A η from
          LinearMap.ext fun _ ↦ mul_add _ _ _, LinearMap.lTensor_add, LinearMap.add_apply, map_add,
          tmul_add]
        abel }
  map_zero' := by ext; simp
  map_add' m m' := by ext; simp [add_tmul]; abel

private theorem extDerivPair_apply (c : ModuleConnection d M) (m : M) (ξ : ExteriorAlgebra A Ω) :
    extDerivPair c D m ξ =
      (LinearMap.mulRight A ξ).lTensor M ((ExteriorAlgebra.ι A).lTensor M (c m)) + m ⊗ₜ D ξ :=
  (rfl)

/-- The pairing `extDerivPair` is balanced over `A`, by the Leibniz rules of `∇` and `D`. -/
private theorem extDerivPair_smul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (a : A) (m : M)
    (ξ : ExteriorAlgebra A Ω) : extDerivPair c D (a • m) ξ = extDerivPair c D m (a • ξ) := by
  rw [extDerivPair_apply, extDerivPair_apply, show LinearMap.mulRight A (a • ξ) =
    a • LinearMap.mulRight A ξ from LinearMap.ext fun _ ↦ mul_smul_comm _ _ _]
  simp only [c.leibniz, map_add, LinearMap.map_smul_of_tower, hD.map_smul,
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
/-- Every connection is transversal to the filtration that is `M` up to `k` and `0` above `k`,
the filtration of the twist `O(-k)` of a module with connection. -/
theorem isGriffithsTransversal_ite (c : ModuleConnection d M) (k : ℤ) :
    c.IsGriffithsTransversal fun j ↦ if j ≤ k then ⊤ else ⊥ := by
  intro j m hm
  by_cases hj : j ≤ k
  · obtain ⟨z, hz⟩ := LinearMap.rTensor_surjective Ω (g := (⊤ : Submodule A M).subtype)
      (fun x ↦ ⟨⟨x, Submodule.mem_top⟩, rfl⟩) (c m)
    have hle : (⊤ : Submodule A M) ≤ if j - 1 ≤ k then ⊤ else ⊥ := by simp [show j - 1 ≤ k by omega]
    refine ⟨(Submodule.inclusion hle).rTensor Ω z, ?_⟩
    rw [← hz, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion]
  · simp only [hj, ite_false, Submodule.mem_bot] at hm
    rw [hm, map_zero]
    exact zero_mem _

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
      have hc := c.toLinearMap.map_smul r m
      rw [toLinearMap_apply, toLinearMap_apply] at hc
      simp only [smul_tmul', liftAddHom_tmul, extDerivPair_apply, RingHom.id_apply, smul_add, hc,
        LinearMap.map_smul_of_tower]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The exterior derivative of a connection on `m ⊗ ξ` is `∇m ∧ ξ + m ⊗ D ξ`. -/
@[simp]
theorem extDeriv_tmul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M)
    (ξ : ExteriorAlgebra A Ω) :
    c.extDeriv hD (m ⊗ₜ ξ) =
      (LinearMap.mulRight A ξ).lTensor M ((ExteriorAlgebra.ι A).lTensor M (c m)) + m ⊗ₜ D ξ :=
  (rfl)

/-- In degree zero the exterior derivative of a connection is the connection itself. -/
theorem extDeriv_tmul_one (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M) :
    c.extDeriv hD (m ⊗ₜ 1) = (ExteriorAlgebra.ι A).lTensor M (c m) := by
  rw [extDeriv_tmul, hD.map_one, tmul_zero, add_zero, LinearMap.mulRight_one, LinearMap.lTensor_id,
    LinearMap.id_apply]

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
    simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply, extDeriv_tmul, hD.map_mul,
      LinearMap.mulRight_mul, LinearMap.lTensor_comp, LinearMap.comp_apply, map_add, tmul_add,
      AlgHom.toLinearMap_apply]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]; abel

/-- The grade involution is `-1` on forms of degree one. -/
private theorem involute_lTensor_ι_lTensor (z : M ⊗[A] Ω) :
    (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor M
        ((ExteriorAlgebra.ι A).lTensor M z) = -(ExteriorAlgebra.ι A).lTensor M z := by
  induction z using TensorProduct.inductionOn with
  | tmul m ω => simp [tmul_neg]
  | add y z hy hz => simp only [map_add, hy, hz, neg_add]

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
    rw [show LinearMap.mulRight A (algebraMap A (ExteriorAlgebra A Ω) a) = a • LinearMap.id from
      LinearMap.ext fun ξ ↦ (Algebra.commutes a ξ).symm.trans (Algebra.smul_def a ξ).symm,
      LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_apply]
  rw [h, extDeriv_mulRight, hD.map_algebraMap, ← h]

/-- The *curvature* `K = d∇ ∘ ∇ : M → M ⊗ ⋀Ω` of a connection, which takes values in forms of
degree two. Unlike `∇` and `d∇`, it is `A`-linear. -/
def curvature (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    M →ₗ[A] M ⊗[A] ExteriorAlgebra A Ω where
  toFun m := c.extDeriv hD ((ExteriorAlgebra.ι A).lTensor M (c m))
  map_add' m m' := by simp only [map_add]
  map_smul' a m := by
    -- `d∇ (a • ∇m) = a • K m - ∇m ∧ da` cancels against `d∇ (m ⊗ da) = ∇m ∧ da`.
    rw [c.leibniz, map_add, map_add, LinearMap.map_smul, extDeriv_smul,
      involute_lTensor_ι_lTensor, LinearMap.lTensor_tmul, extDeriv_tmul, hD.map_ι_apply, tmul_zero,
      add_zero, map_neg, RingHom.id_apply]
    abel

@[simp]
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
  rw [extDeriv_tmul, map_add, extDeriv_mulRight, involute_lTensor_ι_lTensor, extDeriv_tmul,
    hD.map_map, tmul_zero, add_zero, map_neg, curvature_apply]
  abel

/-- A connection is *integrable* when its curvature vanishes. -/
def IsIntegrable (c : ModuleConnection d M) (hD : d.IsExtDeriv D) : Prop :=
  c.curvature hD = 0

theorem isIntegrable_iff (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    c.IsIntegrable hD ↔ ∀ m, c.curvature hD m = 0 := by
  rw [IsIntegrable, LinearMap.ext_iff]
  rfl

/-- **The exterior derivative of a connection squares to zero exactly when the connection is
integrable.** Then `(M ⊗ ⋀•Ω, d∇)` is the de Rham complex of `(M, ∇)`. -/
theorem extDeriv_comp_extDeriv_eq_zero_iff (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    c.extDeriv hD ∘ₗ c.extDeriv hD = 0 ↔ c.IsIntegrable hD := by
  refine ⟨fun h ↦ LinearMap.ext fun m ↦ ?_, fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  · rw [curvature_eq_extDeriv_extDeriv_tmul_one, ← LinearMap.comp_apply, h, LinearMap.zero_apply,
      LinearMap.zero_apply]
  · induction x using TensorProduct.inductionOn with
    | tmul m ξ =>
      rw [LinearMap.comp_apply, extDeriv_extDeriv_tmul, h, LinearMap.zero_apply, map_zero,
        LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- For an integrable connection the exterior derivative squares to zero. -/
theorem IsIntegrable.extDeriv_extDeriv {c : ModuleConnection d M} {hD : d.IsExtDeriv D}
    (hc : c.IsIntegrable hD) (x : M ⊗[A] ExteriorAlgebra A Ω) :
    c.extDeriv hD (c.extDeriv hD x) = 0 :=
  LinearMap.congr_fun ((extDeriv_comp_extDeriv_eq_zero_iff c hD).mpr hc) x

/-! ### Exterior degree and the filtered de Rham complex -/

/-- Wedging an `M`-valued one-form with a form of degree `n` gives a form of degree `n + 1`, with
coefficients in the image of `p` when the one-form has its coefficients there. -/
private theorem mulRight_lTensor_ι_lTensor_mem_range {P : Type*} [AddCommGroup P] [Module A P]
    (p : P →ₗ[A] M) {y : M ⊗[A] Ω} (hy : y ∈ LinearMap.range (p.rTensor Ω)) {n : ℕ}
    {ξ : ExteriorAlgebra A Ω} (hξ : ξ ∈ ⋀[A]^n Ω) :
    (LinearMap.mulRight A ξ).lTensor M ((ExteriorAlgebra.ι A).lTensor M y) ∈
      LinearMap.range (TensorProduct.map p (⋀[A]^(n + 1) Ω).subtype) := by
  obtain ⟨z, rfl⟩ := hy
  induction z using TensorProduct.inductionOn with
  | tmul q ω =>
    exact ⟨q ⊗ₜ ⟨_, TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower ω hξ⟩, by simp⟩
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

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
    refine add_mem (mulRight_lTensor_ι_lTensor_mem_range LinearMap.id (by simp) ξ.property) ?_
    exact ⟨m ⊗ₜ ⟨_, hD.map_mem_exteriorPower ξ.property⟩, by simp⟩
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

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
    refine add_mem (mulRight_lTensor_ι_lTensor_mem_range _ hm ξ.property) ?_
    exact ⟨⟨m, hF (by omega) m.property⟩ ⊗ₜ ⟨_, hD.map_mem_exteriorPower ξ.property⟩, by simp⟩
  | add z z' hz hz' => simpa only [map_add] using add_mem hz hz'

/-! ### Horizontal maps -/

variable [Module R N] [IsScalarTower R A N]

omit [Module R M] [IsScalarTower R A M] [Module R N] [IsScalarTower R A N] in
/-- Maps of coefficients commute with maps of forms. -/
private theorem rTensor_lTensor_apply {P Q : Type*} [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module A Q] (f : M →ₗ[A] N) (g : P →ₗ[A] Q) (y : M ⊗[A] P) :
    f.rTensor Q (g.lTensor M y) = g.lTensor N (f.rTensor P y) := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply]

/-- Horizontal maps commute with the exterior derivatives of the connections. -/
theorem IsHorizontal.rTensor_extDeriv {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hD : d.IsExtDeriv D)
    (x : M ⊗[A] ExteriorAlgebra A Ω) :
    f.rTensor (ExteriorAlgebra A Ω) (c.extDeriv hD x) =
      c'.extDeriv hD (f.rTensor (ExteriorAlgebra A Ω) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m ξ =>
    rw [extDeriv_tmul, map_add, rTensor_lTensor_apply, rTensor_lTensor_apply,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, extDeriv_tmul,
      (isHorizontal_iff c c' f).mp hf m]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Horizontal maps commute with the curvatures of the connections. -/
theorem IsHorizontal.rTensor_curvature {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hD : d.IsExtDeriv D) (m : M) :
    f.rTensor (ExteriorAlgebra A Ω) (c.curvature hD m) = c'.curvature hD (f m) := by
  rw [curvature_apply, hf.rTensor_extDeriv, curvature_apply, (isHorizontal_iff c c' f).mp hf m,
    rTensor_lTensor_apply]

/-! ### The connection `d` on `A` -/

/-- Under `A ⊗ ⋀Ω ≃ ⋀Ω`, the exterior derivative of the connection `d` on `A` is `D`. -/
theorem lid_extDeriv_moduleConnection (hD : d.IsExtDeriv D) (x : A ⊗[A] ExteriorAlgebra A Ω) :
    TensorProduct.lid A (ExteriorAlgebra A Ω) (d.moduleConnection.extDeriv hD x) =
      D (TensorProduct.lid A (ExteriorAlgebra A Ω) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a ξ => simp [hD.map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The connection `d` on `A` is integrable. -/
theorem isIntegrable_moduleConnection (hD : d.IsExtDeriv D) :
    d.moduleConnection.IsIntegrable hD := by
  rw [isIntegrable_iff]
  intro a
  simp [hD.map_ι_apply]

end TauCeti.ModuleConnection
