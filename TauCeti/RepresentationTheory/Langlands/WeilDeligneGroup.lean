/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Norm
public import TauCeti.RepresentationTheory.Langlands.NormDiagonal
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# The Weil–Deligne group

For a group `W` with a continuous positive norm `‖·‖`, the Weil–Deligne group is the semidirect
product `ℂ ⋊ W` in which `w z w⁻¹ = ‖w‖ z`, with the product topology. For the Weil group of a
nonarchimedean local field and its norm `w ↦ q ^ deg(w)`, this is the Weil–Deligne group of the
field: an arithmetic Frobenius scales `ℂ` by `q`, and inertia centralizes `ℂ`.

The Weil–Deligne group maps to `W × SL₂(ℂ)` by
`(z, w) ↦ (w, [[1, z], [0, 1]] · diag(‖w‖^(1/2), ‖w‖^(-1/2)))`. This homomorphism extends the
embedding `w ↦ (w, diag(‖w‖^(1/2), ‖w‖^(-1/2)))` of `W`. It is a closed embedding, and its image
consists of the pairs `(w, g)` with `g` upper triangular with first entry `‖w‖^(1/2)`.
Restriction along it compares representations of `W × SL₂(ℂ)` with Weil–Deligne parameters.

## Main definitions

* `ContinuousMonoidHom.weilDeligneAction`: the action of `W` on `ℂ` through the norm.
* `TauCeti.Langlands.WeilDeligneGroup`: the semidirect product `ℂ ⋊ W`.
* `ContinuousMonoidHom.weilDeligneEmbedding`: the homomorphism to `W × SL₂(ℂ)`.

## Main results

* `TauCeti.Langlands.WeilDeligneGroup.inr_mul_inl_mul_inr_inv`: the relation `w z w⁻¹ = ‖w‖ z`.
* `ContinuousMonoidHom.isClosedEmbedding_weilDeligneEmbedding` and
  `ContinuousMonoidHom.mem_range_weilDeligneEmbedding_iff`: the closed embedding and its image.

## References

* T. Haines, *The stable Bernstein center and test functions for Shimura varieties*, §4 and §5.1.
* B. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, §2.1.
-/

public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup SemidirectProduct TauCeti TauCeti.Langlands Topology
open scoped MatrixGroups SemidirectProduct

variable {W : Type*} [Group W] [TopologicalSpace W]

/-- The action of a group with a positive norm on the additive group of `ℂ`: an element `w`
multiplies by `‖w‖`. -/
def ContinuousMonoidHom.weilDeligneAction (norm : W →ₜ* Units.posSubgroup ℝ) :
    W →* MulAut (Multiplicative ℂ) :=
  (affineAction ℂ).comp ((Units.map Complex.ofRealHom.toMonoidHom).comp
    ((Units.posSubgroup ℝ).subtype.comp norm.toMonoidHom))

/-- An element acts on `ℂ` by multiplication by its norm. -/
@[simp]
theorem ContinuousMonoidHom.toAdd_weilDeligneAction_apply (norm : W →ₜ* Units.posSubgroup ℝ)
    (w : W) (z : Multiplicative ℂ) :
    (norm.weilDeligneAction w z).toAdd = (((norm w).val : ℝ) : ℂ) * z.toAdd := by
  simp [weilDeligneAction]

namespace TauCeti.Langlands

/-- The Weil–Deligne group `ℂ ⋊ W` of a group with a continuous positive norm, in which
`w z w⁻¹ = ‖w‖ z`. Its product topology is available with `open scoped SemidirectProduct`. -/
abbrev WeilDeligneGroup (norm : W →ₜ* Units.posSubgroup ℝ) :=
  Multiplicative ℂ ⋊[norm.weilDeligneAction] W

namespace WeilDeligneGroup

variable (norm : W →ₜ* Units.posSubgroup ℝ)

/-- The defining relation `w z w⁻¹ = ‖w‖ z` of the Weil–Deligne group. -/
theorem inr_mul_inl_mul_inr_inv (w : W) (z : ℂ) :
    (inr w * inl (Multiplicative.ofAdd z) * (inr w)⁻¹ : WeilDeligneGroup norm) =
      inl (Multiplicative.ofAdd ((((norm w).val : ℝ) : ℂ) * z)) := by
  rw [← map_inv, ← inl_aut]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

/-- The Weil–Deligne group is a topological group. -/
instance [IsTopologicalGroup W] : IsTopologicalGroup (WeilDeligneGroup norm) := by
  apply isTopologicalGroup_of_continuous_action
  have h : Continuous fun p : W × Multiplicative ℂ ↦
      Multiplicative.ofAdd ((((norm p.1).val : ℝ) : ℂ) * p.2.toAdd) :=
    continuous_ofAdd.comp ((Complex.continuous_ofReal.comp (Units.continuous_val.comp
      (continuous_subtypeVal.comp (norm.continuous.comp continuous_fst)))).mul
        (continuous_toAdd.comp continuous_snd))
  refine h.congr fun p ↦ Multiplicative.toAdd.injective ?_
  simp

end WeilDeligneGroup

end TauCeti.Langlands

namespace ContinuousMonoidHom

variable (norm : W →ₜ* Units.posSubgroup ℝ)

/-- The homomorphism `(z, w) ↦ (w, [[1, z], [0, 1]] · diag(‖w‖^(1/2), ‖w‖^(-1/2)))` from the
Weil–Deligne group to `W × SL₂(ℂ)`. -/
def weilDeligneEmbedding : WeilDeligneGroup norm →ₜ* W × SL(2, ℂ) :=
  ContinuousMonoidHom.prod ⟨rightHom, continuous_rightHom⟩
    ⟨SemidirectProduct.lift (transvectionHom zero_ne_one) (normDiagonal.comp norm).toMonoidHom
      fun w ↦ MonoidHom.ext fun z ↦ by
        simpa using (normDiagonal_conj_transvection (norm w) z.toAdd).symm,
      continuous_lift
        (((continuous_transvection zero_ne_one).comp continuous_toAdd).congr fun z ↦
          (transvectionHom_apply zero_ne_one z).symm)
        (normDiagonal.comp norm).continuous⟩

/-- The first coordinate of the embedding is the projection to `W`. -/
@[simp]
theorem weilDeligneEmbedding_fst (x : WeilDeligneGroup norm) :
    (norm.weilDeligneEmbedding x).1 = x.right := by
  rfl

/-- The second coordinate of the embedding is the product of an upper transvection and the norm
diagonal. -/
@[simp]
theorem weilDeligneEmbedding_snd (x : WeilDeligneGroup norm) :
    (norm.weilDeligneEmbedding x).2 =
      SpecialLinearGroup.transvection zero_ne_one x.left.toAdd * normDiagonal (norm x.right) := by
  rw [← transvectionHom_apply]
  rfl

/-- On `W` the embedding is `w ↦ (w, diag(‖w‖^(1/2), ‖w‖^(-1/2)))`. -/
@[simp]
theorem weilDeligneEmbedding_inr (w : W) :
    norm.weilDeligneEmbedding (SemidirectProduct.inr w) = norm.normEmbedding w := by
  ext1 <;> simp

/-- On `ℂ` the embedding is the upper unipotent one-parameter subgroup of `SL₂(ℂ)`. -/
@[simp]
theorem weilDeligneEmbedding_inl (z : Multiplicative ℂ) :
    norm.weilDeligneEmbedding (SemidirectProduct.inl z) =
      (1, SpecialLinearGroup.transvection zero_ne_one z.toAdd) := by
  ext1 <;> simp

/-- The matrix coordinate of the embedding is
`[[‖w‖^(1/2), z ‖w‖^(-1/2)], [0, ‖w‖^(-1/2)]]`. -/
theorem weilDeligneEmbedding_snd_val (x : WeilDeligneGroup norm) :
    (norm.weilDeligneEmbedding x).2.val =
      !![(√((norm x.right).val : ℝ) : ℂ), x.left.toAdd * (√((norm x.right).val : ℝ) : ℂ)⁻¹;
        0, (√((norm x.right).val : ℝ) : ℂ)⁻¹] := by
  rw [weilDeligneEmbedding_snd, SpecialLinearGroup.coe_mul, transvection_coe, normDiagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sqrt_norm_ne_zero (w : W) : (√((norm w).val : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr ((Units.mem_posSubgroup _).mp (norm w).property))

/-- The image of the Weil–Deligne group in `W × SL₂(ℂ)` consists of the pairs `(w, g)` with `g`
upper triangular with first entry `‖w‖^(1/2)`. -/
theorem mem_range_weilDeligneEmbedding_iff (p : W × SL(2, ℂ)) :
    p ∈ Set.range norm.weilDeligneEmbedding ↔
      p.2 1 0 = 0 ∧ p.2 0 0 = (√((norm p.1).val : ℝ) : ℂ) := by
  constructor
  · rintro ⟨x, rfl⟩
    have h := norm.weilDeligneEmbedding_snd_val x
    exact ⟨by simpa using congr($h 1 0), by simpa using congr($h 0 0)⟩
  · rintro ⟨h10, h00⟩
    have hs := norm.sqrt_norm_ne_zero p.1
    have h11 : p.2 1 1 = (√((norm p.1).val : ℝ) : ℂ)⁻¹ := by
      have hdet := p.2.det_coe
      rw [Matrix.det_fin_two, h10, mul_zero, sub_zero, h00] at hdet
      exact eq_inv_of_mul_eq_one_right hdet
    refine ⟨⟨Multiplicative.ofAdd (p.2 0 1 * p.2 0 0), p.1⟩, Prod.ext (by simp) ?_⟩
    apply Subtype.ext
    rw [weilDeligneEmbedding_snd_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h10, h00, h11, hs]

/-- The homomorphism from the Weil–Deligne group to `W × SL₂(ℂ)` is a topological embedding. -/
theorem isEmbedding_weilDeligneEmbedding : IsEmbedding norm.weilDeligneEmbedding := by
  let f (p : W × SL(2, ℂ)) : WeilDeligneGroup norm :=
    ⟨Multiplicative.ofAdd (p.2 0 1 * p.2 0 0), p.1⟩
  have hf : Continuous f :=
    (continuous_ofAdd.comp (by fun_prop : Continuous fun p : W × SL(2, ℂ) ↦ p.2 0 1 * p.2 0 0))
      |>.semidirectProduct_mk continuous_fst
  refine Function.LeftInverse.isEmbedding (f := f) (fun x ↦ ?_) hf
    norm.weilDeligneEmbedding.continuous
  have h := norm.weilDeligneEmbedding_snd_val x
  ext1
  · apply Multiplicative.toAdd.injective
    simp only [f, toAdd_ofAdd, h]
    simp [norm.sqrt_norm_ne_zero x.right]
  · simp [f]

/-- The homomorphism from the Weil–Deligne group to `W × SL₂(ℂ)` is a closed embedding. -/
theorem isClosedEmbedding_weilDeligneEmbedding :
    IsClosedEmbedding norm.weilDeligneEmbedding := by
  refine ⟨norm.isEmbedding_weilDeligneEmbedding, ?_⟩
  have hsqrt : Continuous fun p : W × SL(2, ℂ) ↦ (√((norm p.1).val : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (Units.continuous_val.comp
      (continuous_subtypeVal.comp (norm.continuous.comp continuous_fst))))
  have hrange : Set.range norm.weilDeligneEmbedding =
      {p | p.2 1 0 = 0} ∩ {p | p.2 0 0 = (√((norm p.1).val : ℝ) : ℂ)} :=
    Set.ext norm.mem_range_weilDeligneEmbedding_iff
  rw [hrange]
  exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) hsqrt)

end ContinuousMonoidHom

namespace TauCeti.ClassFieldTheory

open _root_.ValuativeRel

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- In the Weil–Deligne group of a nonarchimedean local field with residue field of cardinality
`q`, an arithmetic Frobenius lift scales `ℂ` by `q`. -/
theorem weilDeligneGroup_conj_inl_of_isArithFrobeniusLift {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w)) (z : ℂ) :
    (inr w * inl (Multiplicative.ofAdd z) * (inr w)⁻¹ : WeilDeligneGroup (weilAbsNorm K)) =
      inl (Multiplicative.ofAdd ((Nat.card 𝓀[K] : ℂ) * z)) := by
  rw [WeilDeligneGroup.inr_mul_inl_mul_inr_inv, coe_weilAbsNorm_of_isArithFrobeniusLift K hw,
    Complex.ofReal_natCast]

/-- Inertia centralizes `ℂ` in the Weil–Deligne group of a nonarchimedean local field. -/
theorem weilDeligneGroup_commute_inr_inertiaToWeil (σ : inertiaSubgroup K)
    (z : Multiplicative ℂ) :
    Commute (inr (inertiaToWeil K σ) : WeilDeligneGroup (weilAbsNorm K)) (inl z) := by
  rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul]
  simpa using WeilDeligneGroup.inr_mul_inl_mul_inr_inv (weilAbsNorm K) (inertiaToWeil K σ) z.toAdd

/-- The norm diagonal of an arithmetic Frobenius lift is `diag(q^(1/2), q^(-1/2))`. -/
theorem normDiagonal_weilAbsNorm_val_of_isArithFrobeniusLift {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w)) :
    (normDiagonal (weilAbsNorm K w)).val =
      !![(√(Nat.card 𝓀[K]) : ℂ), 0; 0, (√(Nat.card 𝓀[K]) : ℂ)⁻¹] := by
  rw [normDiagonal_val, coe_weilAbsNorm_of_isArithFrobeniusLift K hw]

end TauCeti.ClassFieldTheory
