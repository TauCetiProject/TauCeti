/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.NumberTheory.LocalField.QuasiCharacter
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.FinTwo
import TauCeti.NumberTheory.LocalField.AddChar.TranslationInvariant
import TauCeti.NumberTheory.LocalField.Topology

/-!
# Irreducibility from an eigenfunctional of the Borel subgroup of `GL₂`

Let `F` be a nonarchimedean local field and `V` a smooth complex representation of `GL₂(F)`. Let
`l` be a linear form on `V` on which the upper triangular matrices act by a character:
`l (!![a, b; 0, d] v) = η₁(a) η₂(d) l v`. If no nonzero `v` has `l (g v) = 0` for all `g`, then `V`
is a space of functions `g ↦ l (g v)` on `GL₂(F)`, that is, a subrepresentation of an induced
representation. This file proves that `V` is irreducible if `η₁ ≠ η₂` and `η₁ ≠ η₂ |·|²`.

The proof works in the restriction to the big cell, `φ_v(x) = l (w n(x) v)`, for the Weyl element
`w` and `n(x) = !![1, x; 0, 1]`. On the kernel of `l` the function `φ_v` has compact support and
determines `v`. The matrices `n(y)` translate it, and the diagonal matrices dilate it up to a
scalar. Let `W` be a nonzero subrepresentation of `V`.

* If `l` were injective on `W`, all `n(y)` would act trivially on `W`, hence so would `SL₂(F)`, and
  `η₁ = η₂`. So `W` has a nonzero element in the kernel of `l`, and by
  `Submodule.mem_of_integral_eq_zero` it contains all `v` in the kernel of `l` with `∫ φ_v = 0`.
* So `(n(y) - 1)² V ⊆ W` for all `y`. A smooth representation in characteristic zero in which
  `(n(y) - 1)² = 0` is trivial on `SL₂(F)`, so `SL₂(F)` acts trivially on `V / W`.
* The matrix `!![t, 0; 0, t⁻¹]` multiplies `∫ φ_v` by `η₂(t) η₁(t)⁻¹ |t|²`. If this is not `1` for
  some `t`, then `W` contains the kernel of `l`, and so `W = V`.

## Main results

* `Representation.apply_eq_one_of_det_eq_one_of_sq_eq_zero`: the group `SL₂(F)` acts trivially on a
  smooth representation without torsion if `(n(y) - 1)² = 0` for some `y ≠ 0`.
* `Representation.isIrreducible_of_borelFunctional`: the criterion for irreducibility.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9. The proof here restricts to the big cell
  and uses Fourier analysis on `F` in place of the Jacquet module and the mirabolic subgroup.
-/

public section

open Matrix Matrix.GeneralLinearGroup MeasureTheory ValuativeRel TauCeti Filter Topology

namespace Representation

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V]

section Algebra

variable [Module ℂ V] {ρ : Representation ℂ (GL (Fin 2) F) V} {l : V →ₗ[ℂ] ℂ} {η₁ η₂ : Fˣ →* ℂˣ}

/-- The function `φ_v(x) = l (w n(x) v)` on the big cell, linear in `v`. -/
private def bigCell (ρ : Representation ℂ (GL (Fin 2) F) V) (l : V →ₗ[ℂ] ℂ) :
    V →ₗ[ℂ] F → ℂ :=
  LinearMap.pi fun x ↦ l ∘ₗ ρ (GL2WeylElement F * upperRightHom x)

private theorem bigCell_apply (v : V) (x : F) :
    bigCell ρ l v x = l (ρ (GL2WeylElement F * upperRightHom x) v) := rfl

private theorem bigCell_upperRightHom (v : V) (x y : F) :
    bigCell ρ l (ρ (upperRightHom y) v) x = bigCell ρ l v (x + y) := by
  simp only [bigCell_apply, AddChar.map_add_eq_mul, map_mul, mul_apply_eq_comp]

variable (hl : ∀ a d b v, l (ρ (GL2Borel.mk a d b) v) = η₁ a * η₂ d * l v)

include hl in
private theorem apply_upperRightHom (y : F) (v : V) : l (ρ (upperRightHom y) v) = l v := by
  have : upperRightHom y = GL2Borel.mk 1 1 y := by ext; simp
  simpa [this] using hl 1 1 y v

include hl in
private theorem bigCell_mk (a d : Fˣ) (v : V) (x : F) :
    bigCell ρ l (ρ (GL2Borel.mk a d 0) v) x =
      η₁ d * η₂ a * bigCell ρ l v (((a⁻¹ * d : Fˣ) : F) * x) := by
  have : GL2WeylElement F * upperRightHom x * GL2Borel.mk a d 0 =
      GL2Borel.mk d a 0 * (GL2WeylElement F * upperRightHom ((a⁻¹ * d : Fˣ) * x)) :=
    GeneralLinearGroup.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
  rw [bigCell_apply, bigCell_apply, ← hl d a 0, ← mul_apply_eq_comp, ← map_mul, this, map_mul,
    mul_apply_eq_comp]

include hl in
private theorem bigCell_eq_mul (x : Fˣ) (v : V) :
    bigCell ρ l v x = η₁ (-x⁻¹) * η₂ x *
      l (ρ (GL2WeylElement F * upperRightHom ((x⁻¹ : Fˣ) : F) * GL2WeylElement F) v) := by
  have : GL2WeylElement F * upperRightHom (x : F) = GL2Borel.mk (-x⁻¹) x 1 *
      (GL2WeylElement F * upperRightHom ((x⁻¹ : Fˣ) : F) * GL2WeylElement F) :=
    GeneralLinearGroup.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← hl _ _ 1, ← mul_apply_eq_comp, ← map_mul, ← this, bigCell_apply]

include hl in
private theorem apply_eq_zero_of_bigCell {v : V} (hv : l v = 0) (h : bigCell ρ l v = 0)
    (g : GL (Fin 2) F) : l (ρ g v) = 0 := by
  by_cases hg : g 1 0 = 0
  · obtain ⟨a, d, b, rfl⟩ := GL2Borel.mem_iff_exists_mk.1 (GL2Borel.mem_iff.2 hg)
    rw [hl, hv, mul_zero]
  · have hdet := g.det_ne_zero
    rw [Matrix.det_fin_two] at hdet
    have : g = GL2Borel.mk (Units.mk0 (-(g 0 0 * g 1 1 - g 0 1 * g 1 0) / g 1 0)
        (div_ne_zero (neg_ne_zero.2 hdet) hg)) (Units.mk0 (g 1 0) hg) (g 0 0) *
        (GL2WeylElement F * upperRightHom (g 1 1 / g 1 0)) :=
      GeneralLinearGroup.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          field_simp
        ring
    rw [this, map_mul, mul_apply_eq_comp, hl, ← bigCell_apply, h, Pi.zero_apply, mul_zero]

end Algebra

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

section Unipotent

variable {k : Type*} [CommSemiring k] [Module k V] [HasUniqueDiv V]
  {σ : Representation k (GL (Fin 2) F) V}

/-- In a smooth representation of `GL₂(F)` on a torsion-free group, a matrix `n = !![1, y; 0, 1]`
with `(n - 1)² = 0` acts trivially: for some `m > 0` the matrix `n ^ m = !![1, m y; 0, 1]` fixes a
given vector, and it acts by `1 + m (n - 1)`. -/
theorem apply_upperRightHom_eq_one_of_sq_eq_zero [IsSmooth σ] {y : F}
    (h : (σ (upperRightHom y) - 1) ^ 2 = 0) : σ (upperRightHom y) = 1 := by
  refine LinearMap.ext fun v ↦ ?_
  -- Some positive multiple of `y` lies in the open subgroup of all `x` with `n(x) v = v`.
  let U : AddSubgroup F := (σ.stabilizer v).toAddSubgroup.comap upperRightHom.toAddMonoidHom
  let H : AddSubgroup 𝒪[F] := U.comap ((AddMonoidHom.mulRight y).comp 𝒪[F].subtype.toAddMonoidHom)
  have hH : IsOpen (H : Set 𝒪[F]) := (IsSmooth.isOpen_stabilizer v).preimage
    (continuous_upperRightHom.comp (continuous_subtypeVal.mul continuous_const))
  have := H.quotient_finite_of_isOpen hH
  obtain ⟨n, hn, -, hnH⟩ := H.exists_nsmul_mem_of_index_ne_zero H.index_ne_zero_of_finite 1
  have hv : σ (upperRightHom (n • y)) v = v := by simpa [H, U, mem_stabilizer] using hnH
  rw [AddChar.map_nsmul_eq_pow, map_pow, ← add_sub_cancel 1 (σ (upperRightHom y)),
    one_add_pow_of_sq_eq_zero h] at hv
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    add_eq_left] at hv
  exact sub_eq_zero.1 ((smul_eq_zero.1 hv).resolve_left hn.ne')

/-- If `(n - 1)² = 0` for some matrix `n = !![1, y; 0, 1]` with `y ≠ 0` in a smooth representation
of `GL₂(F)` on a torsion-free group, then the matrices of determinant one act trivially. -/
theorem apply_eq_one_of_det_eq_one_of_sq_eq_zero [IsSmooth σ] {y : F} (hy : y ≠ 0)
    (h : (σ (upperRightHom y) - 1) ^ 2 = 0) {g : GL (Fin 2) F} (hg : g.det = 1) : σ g = 1 :=
  ker_det_le_of_isNilpotent_sub_one_of_mem (N := MonoidHom.ker σ)
    ⟨2, by ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]⟩
    (fun h1 ↦ hy (injective_upperRightHom (h1.trans (AddChar.map_zero_eq_one _).symm)))
    (apply_upperRightHom_eq_one_of_sq_eq_zero h) hg

end Unipotent

variable [Module ℂ V] {ρ : Representation ℂ (GL (Fin 2) F) V} {l : V →ₗ[ℂ] ℂ} {η₁ η₂ : Fˣ →* ℂˣ}

private theorem isLocallyConstant_bigCell [IsSmooth ρ] (v : V) :
    IsLocallyConstant (bigCell ρ l v) :=
  ((ρ.isLocallyConstant_orbit v).comp l).comp_continuous
    (continuous_const.mul continuous_upperRightHom)

variable (hl : ∀ a d b v, l (ρ (GL2Borel.mk a d b) v) = η₁ a * η₂ d * l v)

include hl

private theorem hasCompactSupport_bigCell [IsSmooth ρ] {v : V} (hv : l v = 0) :
    HasCompactSupport (bigCell ρ l v) := by
  -- The matrices `w n(z) w` with `z` in a ball around `0` fix `v`.
  have hcont : Continuous fun z : F ↦ GL2WeylElement F * upperRightHom z * GL2WeylElement F :=
    (continuous_const.mul continuous_upperRightHom).mul continuous_const
  obtain ⟨m, -, hm⟩ := (hasBasis_nhds_zero_valuation_le_uniformizer_zpow F).mem_iff.1
    (((IsSmooth.isOpen_stabilizer (ρ := ρ) v).preimage hcont).mem_nhds (x := 0) (by
      simp [mul_assoc, -upperRightHom_apply]))
  refine HasCompactSupport.intro (isCompact_leAddSubgroup F (uniformizer F ^ (-m)))
    fun x hx ↦ ?_
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (zero_mem _)
  lift x to Fˣ using hx0.isUnit
  have hxm : ((x⁻¹ : Fˣ) : F) ∈ {z | valuation F z ≤ uniformizer F ^ m} := by
    rw [SetLike.mem_coe, Valuation.mem_leAddSubgroup_iff, not_le] at hx
    rw [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, map_inv₀]
    simpa using (inv_strictAnti₀ (zpow_pos uniformizer_pos _) hx).le
  rw [bigCell_eq_mul hl, mem_stabilizer.1 (hm hxm), hv, mul_zero]

private theorem integrable_bigCell [IsSmooth ρ] [MeasurableSpace F] [BorelSpace F] {v : V}
    (hv : l v = 0) : Integrable (bigCell ρ l v) Measure.addHaar :=
  (isLocallyConstant_bigCell v).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_bigCell hl hv)

private theorem exists_mem_apply_eq_zero [IsSmooth ρ] (h₁ : η₁ ≠ η₂) {W : Subrepresentation ρ}
    (hW : W ≠ ⊥) : ∃ u ∈ W, l u = 0 ∧ u ≠ 0 := by
  by_contra! h
  -- Otherwise the upper unitriangular matrices, and hence `SL₂(F)`, act trivially on `W`.
  have hSL (t : Fˣ) {u : V} (hu : u ∈ W) : ρ (GL2Borel.mk t t⁻¹ 0) u = u := by
    have : HasUniqueDiv W.toSubmodule := .of_isTorsionFree ℂ _
    have h1 := apply_eq_one_of_det_eq_one_of_sq_eq_zero (σ := W.toRepresentation)
      (one_ne_zero (α := F)) ?_ (g := GL2Borel.mk t t⁻¹ 0) (by simp)
    · exact congrArg Subtype.val (LinearMap.congr_fun h1 ⟨u, hu⟩)
    · have : W.toRepresentation (upperRightHom 1) = 1 := LinearMap.ext fun u ↦ Subtype.ext <|
        sub_eq_zero.1 <| h _
          (W.toSubmodule.sub_mem (W.apply_mem_toSubmodule _ u.property) u.property) <|
            (map_sub l _ _).trans (sub_eq_zero.2 (apply_upperRightHom hl 1 u))
      rw [this, sub_self, zero_pow two_ne_zero]
  obtain ⟨u, hu, hu0⟩ := W.toSubmodule.exists_mem_ne_zero_of_ne_bot
    fun h ↦ hW (Subrepresentation.toSubmodule_injective h)
  have hlu : l u ≠ 0 := fun hlu ↦ hu0 (h u hu hlu)
  refine h₁ (MonoidHom.ext fun t ↦ ?_)
  have := hl t t⁻¹ 0 u
  rw [hSL t hu, eq_comm, mul_eq_right₀ hlu, ← Units.val_mul, Units.val_eq_one, map_inv,
    mul_inv_eq_one] at this
  exact this

private theorem mem_of_integral_bigCell_eq_zero [IsSmooth ρ] [MeasurableSpace F] [BorelSpace F]
    (hinj : ∀ v, (∀ g, l (ρ g v) = 0) → v = 0) {W : Subrepresentation ρ} {u v : V} (hu : u ∈ W)
    (hlu : l u = 0) (hu0 : u ≠ 0) (hv : l v = 0)
    (h0 : ∫ x, bigCell ρ l v x ∂Measure.addHaar = 0) : v ∈ W := by
  let M : Submodule ℂ (F → ℂ) := (W.toSubmodule ⊓ LinearMap.ker l).map (bigCell ρ l)
  have hM {f : F → ℂ} : f ∈ M ↔ ∃ w ∈ W, l w = 0 ∧ bigCell ρ l w = f := by
    simp [M, Submodule.mem_map, and_assoc]
  have hinj' {v : V} (hv : l v = 0) (h : bigCell ρ l v = 0) : v = 0 :=
    hinj v (apply_eq_zero_of_bigCell hl hv h)
  have hmem : bigCell ρ l v ∈ M := by
    refine Submodule.mem_of_integral_eq_zero ?_ ?_ ?_ ?_ Measure.addHaar
      (isLocallyConstant_bigCell v) (hasCompactSupport_bigCell hl hv) h0
    · rintro _ hf
      obtain ⟨w, -, hlw, rfl⟩ := hM.1 hf
      exact ⟨isLocallyConstant_bigCell w, hasCompactSupport_bigCell hl hlw⟩
    · rintro _ hf y
      obtain ⟨w, hw, hlw, rfl⟩ := hM.1 hf
      exact hM.2 ⟨_, W.apply_mem_toSubmodule (upperRightHom y) hw,
        by rw [apply_upperRightHom hl, hlw], funext fun x ↦ bigCell_upperRightHom w x y⟩
    · rintro _ hf a
      obtain ⟨w, hw, hlw, rfl⟩ := hM.1 hf
      refine hM.2 ⟨(η₁ a : ℂ)⁻¹ • ρ (GL2Borel.mk 1 a 0) w,
        W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule _ hw), by simp [hl, hlw],
        funext fun x ↦ ?_⟩
      rw [map_smul, Pi.smul_apply, bigCell_mk hl]
      simp
    · exact M.ne_bot_iff.2 ⟨_, hM.2 ⟨u, hu, hlu, rfl⟩, fun h ↦ hu0 (hinj' hlu h)⟩
  obtain ⟨w, hw, hlw, hwv⟩ := hM.1 hmem
  rwa [← sub_eq_zero.1 (hinj' (v := w - v) (by rw [map_sub, hlw, hv, sub_self])
    (by rw [map_sub, hwv, sub_self]))]

/-- If a subrepresentation `W` contains all `v` with `l v = 0` and `∫ φ_v = 0`, then `SL₂(F)` acts
trivially on `V / W`. This is stated for the diagonal matrices. -/
private theorem apply_mk_sub_mem [IsSmooth ρ] [MeasurableSpace F] [BorelSpace F]
    {W : Subrepresentation ρ}
    (hW : ∀ v, l v = 0 → ∫ x, bigCell ρ l v x ∂Measure.addHaar = 0 → v ∈ W) (t : Fˣ) (v : V) :
    ρ (GL2Borel.mk t t⁻¹ 0) v - v ∈ W := by
  have hn {v : V} (hv : l v = 0) : ρ (upperRightHom 1) v - v ∈ W := by
    refine hW _ (by rw [map_sub, apply_upperRightHom hl, sub_self]) ?_
    have hi := integrable_bigCell hl hv
    simp only [map_sub, Pi.sub_apply, bigCell_upperRightHom]
    rw [integral_sub (hi.comp_add_right 1) hi, integral_add_right_eq_self (bigCell ρ l v) 1,
      sub_self]
  have : HasUniqueDiv (V ⧸ W.toSubmodule) := .of_isTorsionFree ℂ _
  have h1 := apply_eq_one_of_det_eq_one_of_sq_eq_zero (σ := W.quotient) (one_ne_zero (α := F))
    ?_ (g := GL2Borel.mk t t⁻¹ 0) (by simp)
  · exact (Submodule.Quotient.eq _).1 (LinearMap.congr_fun h1 (Submodule.Quotient.mk v))
  · refine LinearMap.ext fun v ↦ ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).2 (hn (v := ρ (upperRightHom 1) v - v)
      (by rw [map_sub, apply_upperRightHom hl, sub_self]))

/-- The matrix `!![t, 0; 0, t⁻¹]` multiplies `∫ φ_v` by `η₁(t)⁻¹ η₂(t) |t|²`. -/
private theorem integral_bigCell_mk [MeasurableSpace F] [BorelSpace F] (t : Fˣ) (v : V) :
    ∫ x, bigCell ρ l (ρ (GL2Borel.mk t t⁻¹ 0) v) x ∂Measure.addHaar =
      η₁ t⁻¹ * η₂ t * (normalizedAbsoluteValue F (t : F) : ℝ) ^ 2 *
        ∫ x, bigCell ρ l v x ∂Measure.addHaar := by
  rw [funext (bigCell_mk hl t t⁻¹ v), integral_const_mul,
    Measure.integral_comp_mul_left_addHaar Measure.addHaar (Units.ne_zero _)]
  simp [← mul_assoc, sq]

/-- **A criterion for the irreducibility of a representation of `GL₂(F)`.** Let `l` be a linear form
on a smooth complex representation `V ≠ 0` with `l (!![a, b; 0, d] v) = η₁(a) η₂(d) l v`, such that
no nonzero `v` has `l (g v) = 0` for all `g`. If `η₁ ≠ η₂` and `η₁ ≠ η₂ |·|²`, then `V` is
irreducible. Both conditions are needed: for `η₁ = η₂` the smooth induction of the character of the
Borel subgroup contains the line of `η₁ ∘ det`, and for `η₁ = η₂ |·|²` it has such a quotient. See
`TauCeti.SmoothRep.isIrreducible_normalizedParabolicIndGL_fin_two_iff`. -/
theorem isIrreducible_of_borelFunctional [Nontrivial V] [IsSmooth ρ]
    (hinj : ∀ v, (∀ g, l (ρ g v) = 0) → v = 0) (h₁ : η₁ ≠ η₂)
    (h₂ : η₁ ≠ η₂ * (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ) ^ 2) :
    ρ.IsIrreducible := by
  refine IsSimpleOrder.of_forall_eq_top fun W hW ↦ ?_
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  obtain ⟨u, hu, hlu, hu0⟩ := exists_mem_apply_eq_zero hl h₁ hW
  have hker (v : V) (hv : l v = 0) (h0 : ∫ x, bigCell ρ l v x ∂Measure.addHaar = 0) : v ∈ W :=
    mem_of_integral_bigCell_eq_zero hl hinj hu hlu hu0 hv h0
  -- The torus scales the integral by a factor `c ≠ 1`, so the kernel of `l` is contained in `W`.
  have hkerW (v : V) (hv : l v = 0) : v ∈ W := by
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 h₂
    set c : ℂ := η₁ t⁻¹ * η₂ t * (normalizedAbsoluteValue F (t : F) : ℝ) ^ 2 with hc
    have hcv : ρ (GL2Borel.mk t t⁻¹ 0) v - c • v ∈ W := by
      refine hker _ (by simp [hl, hv]) ?_
      have hlv : l (ρ (GL2Borel.mk t t⁻¹ 0) v) = 0 := by rw [hl, hv, mul_zero]
      rw [map_sub, map_smul, integral_sub' (integrable_bigCell hl hlv)
        ((integrable_bigCell hl hv).smul c), integral_bigCell_mk hl]
      simp only [Pi.smul_apply]
      rw [integral_smul, smul_eq_mul, sub_self]
    have hc1 : c - 1 ≠ 0 := by
      rw [sub_ne_zero, hc, map_inv, Units.val_inv_eq_inv_val, mul_assoc, ne_eq,
        inv_mul_eq_one₀ (Units.ne_zero _), ← coe_normalizedAbsCpowCharacter_one_apply]
      exact fun h ↦ ht (Units.ext h)
    have := W.toSubmodule.sub_mem (apply_mk_sub_mem hl hker t v) hcv
    rw [sub_sub_sub_cancel_left] at this
    exact (W.toSubmodule.smul_mem_iff hc1).1 (by rwa [sub_smul, one_smul])
  obtain ⟨w, hw, hlw⟩ : ∃ w ∈ W, l w ≠ 0 := by
    by_contra! h
    exact hu0 (hinj u fun g ↦ h _ (W.apply_mem_toSubmodule g hu))
  -- The kernel of `l` is a maximal subspace.
  have hl0 : l ≠ 0 := fun h ↦ hlw (by rw [h, LinearMap.zero_apply])
  have hmax := LinearMap.isCoatom_ker_of_surjective (LinearMap.surjective_of_ne_zero hl0)
  refine Subrepresentation.toSubmodule_injective ((hmax.le_iff.1 hkerW).resolve_right fun h ↦ ?_)
  exact hlw (h.le hw)

end Representation
