/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
public import TauCeti.RepresentationTheory.Whittaker.UpperUnitriangular
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Analysis.Fourier.Archimedean.PontryaginDual
import TauCeti.FieldTheory.SquareClassGroup.Real
import TauCeti.NumberTheory.LocalField.AddChar.PontryaginDual
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic

/-!
# Whittaker data for the special linear group

A tuple `b` of units of a field `F` consists of the values `tⱼ / tⱼ₊₁` of the simple roots at a
diagonal matrix `t` of determinant one exactly when `∏ⱼ bⱼ ^ (j + 1)` is an `(n + 1)`-th power.
So over a local field the Whittaker data of `SLₙ₊₁(F)` are indexed by `Fˣ ⧸ (Fˣ)ⁿ⁺¹`: the class of
`∏ⱼ aⱼ ^ (j + 1)` corresponds to the character `u ↦ ψ (∑ⱼ aⱼ uⱼ,ⱼ₊₁)`. For `SL₂` these are the
square classes of `F`, and there are four of them for a nonarchimedean local field of odd residue
characteristic, two for `ℝ` and one for `ℂ`.

## Main declarations

* `TauCeti.WhittakerDatum.mem_simpleRootValues_range_toGL_iff`: the values of the simple roots
  on `SLₙ₊₁(F)`.
* `TauCeti.WhittakerDatum.specialLinearGroupEquiv`: the Whittaker data of `SLₙ₊₁(F)` are indexed by
  `Fˣ ⧸ (Fˣ)ⁿ⁺¹`.
* `TauCeti.WhittakerDatum.natCard_specialLinearGroup_two_localField`,
  `natCard_specialLinearGroup_two_real`, `natCard_specialLinearGroup_complex`: the number of
  Whittaker data.

## References

* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §9.
-/

public section

open Matrix Topology ValuativeRel

namespace TauCeti

namespace UpperUnitriangularGroup

/-- The simple root subgroups of `GLₙ₊₁(R)` restrict to the transvection subgroups of
`SLₙ₊₁(R)`. -/
theorem comap_toGL_simpleRootSubgroup {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    (simpleRootSubgroup R i).comap SpecialLinearGroup.toGL =
      (SpecialLinearGroup.transvectionHom (A := R) i.castSucc_lt_succ.ne).range := by
  ext g
  simp only [Subgroup.mem_comap, mem_simpleRootSubgroup_iff, MonoidHom.mem_range,
    Multiplicative.exists, SpecialLinearGroup.transvectionHom_apply, toAdd_ofAdd,
    ← toGL_transvection_eq_transvectionUnit, SpecialLinearGroup.toGL_injective.eq_iff]

end UpperUnitriangularGroup

namespace WhittakerDatum

section Algebra

/-- The product `∏ⱼ (tⱼ / tⱼ₊₁) ^ (j + 1)` telescopes to `(∏ⱼ tⱼ) / tₙ ^ (n + 1)`. -/
private theorem prod_div_succ_pow_mul {G : Type*} [CommGroup G] {n : ℕ} (t : Fin (n + 1) → G) :
    (∏ j : Fin n, (t j.castSucc / t j.succ) ^ (j + 1 : ℕ)) * t (Fin.last n) ^ (n + 1) =
      ∏ j, t j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (f := t), ← ih fun j ↦ t j.castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.succ_castSucc, Fin.succ_last, div_pow]
    rw [pow_succ (t (Fin.last (n + 1))) (n + 1)]
    rw [mul_assoc, ← mul_assoc (_ / _), div_mul_cancel, mul_assoc]

variable (F : Type*) [Field F] (n : ℕ)

/-- The homomorphism `b ↦ ∏ⱼ bⱼ ^ (j + 1)`. -/
private def weightHom : (Fin n → Fˣ) →* Fˣ where
  toFun b := ∏ j, b j ^ (j + 1 : ℕ)
  map_one' := by simp
  map_mul' a b := by simp [mul_pow, Finset.prod_mul_distrib]

variable {F n}

/-- A tuple `b` consists of the values of the simple roots at an upper-triangular element of
`SLₙ₊₁(F)` exactly when `∏ⱼ bⱼ ^ (j + 1)` is an `(n + 1)`-th power. -/
theorem mem_simpleRootValues_range_toGL_iff {b : Fin n → Fˣ} :
    b ∈ simpleRootValues (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin (n + 1)) F →* _).range ↔
      ∏ j, b j ^ (j + 1 : ℕ) ∈ (powMonoidHom (n + 1) : Fˣ →* Fˣ).range := by
  simp only [mem_simpleRootValues_iff, SpecialLinearGroup.range_toGL_eq_ker_det,
    MonoidHom.mem_ker, UpperTriangularGroup.det_coe_eq_prod_diag]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨(UpperTriangularGroup.diag g (Fin.last n))⁻¹, ?_⟩
    rw [← prod_div_succ_pow_mul] at hg
    simpa [inv_pow] using (eq_inv_of_mul_eq_one_left hg).symm
  · rintro ⟨c, hc⟩
    obtain ⟨t, ht⟩ := UpperTriangularGroup.exists_simpleRootHom_diagonalHom_eq b
    have ht' (j : Fin n) : t j.castSucc / t j.succ = b j := by
      simpa using congrFun ht j
    -- rescale `t` so that the determinant becomes one
    let s : Fin (n + 1) → Fˣ := fun j ↦ (c * t (Fin.last n))⁻¹ * t j
    have hs (j : Fin n) : s j.castSucc / s j.succ = b j := by
      simp only [s, mul_div_mul_left_eq_div, ht']
    refine ⟨UpperTriangularGroup.diagonalHom s, ?_, funext fun j ↦ by simp [hs]⟩
    rw [UpperTriangularGroup.diag_diagonalHom, ← prod_div_succ_pow_mul]
    simp only [hs, ← hc, powMonoidHom_apply, ← mul_pow, s]
    simp

/-- The class of `∏ⱼ bⱼ ^ (j + 1)` identifies the cokernel of the simple roots of `SLₙ₊₁` on its
diagonal torus with `Fˣ ⧸ (Fˣ)ⁿ⁺¹`. -/
private theorem exists_quotient_mulEquiv :
    ∃ e : ((Fin n → Fˣ) ⧸ simpleRootValues
        (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin (n + 1)) F →* _).range) ≃*
        Fˣ ⧸ (powMonoidHom (n + 1) : Fˣ →* Fˣ).range,
      ∀ b : Fin n → Fˣ, e b = ((∏ j, b j ^ (j + 1 : ℕ) : Fˣ) : Fˣ ⧸ _) := by
  let f := (QuotientGroup.mk' (powMonoidHom (n + 1) : Fˣ →* Fˣ).range).comp (weightHom F n)
  have hker : simpleRootValues
      (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin (n + 1)) F →* _).range = f.ker := by
    ext b
    rw [mem_simpleRootValues_range_toGL_iff, MonoidHom.mem_ker]
    exact (QuotientGroup.eq_one_iff _).symm
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    cases n with
    | zero => exact ⟨1, (QuotientGroup.eq.2 ⟨_, by simp [weightHom]; rfl⟩)⟩
    | succ n =>
      refine ⟨Pi.mulSingle 0 x, congrArg (QuotientGroup.mk' _) ?_⟩
      change ∏ j : Fin (n + 1), (Pi.mulSingle 0 x : Fin (n + 1) → Fˣ) j ^ (j + 1 : ℕ) = x
      rw [Fintype.prod_eq_single 0 fun j hj ↦ by simp [Pi.mulSingle_eq_of_ne hj]]
      simp
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj), fun b ↦ rfl⟩

end Algebra

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
  {ψ : AddChar F Circle}

private theorem coe_toGLContinuousMonoidHom_eq :
    ((SpecialLinearGroup.toGLContinuousMonoidHom :
      SpecialLinearGroup (Fin (n + 1)) F →ₜ* GL (Fin (n + 1)) F) :
        SpecialLinearGroup (Fin (n + 1)) F →* GL (Fin (n + 1)) F) = SpecialLinearGroup.toGL :=
  MonoidHom.ext (congrFun SpecialLinearGroup.coe_toGLContinuousMonoidHom)

/-- Upper-unitriangular matrices have determinant one. -/
theorem upperUnitriangularGroup_le_range_toGL :
    upperUnitriangularGroup (Fin (n + 1)) F ≤
      ((SpecialLinearGroup.toGLContinuousMonoidHom :
        SpecialLinearGroup (Fin (n + 1)) F →ₜ* GL (Fin (n + 1)) F) :
          SpecialLinearGroup (Fin (n + 1)) F →* GL (Fin (n + 1)) F).range := by
  rw [coe_toGLContinuousMonoidHom_eq, SpecialLinearGroup.range_toGL_eq_ker_det]
  intro u hu
  rw [MonoidHom.mem_ker, UpperTriangularGroup.det_coe_eq_prod_diag
    ⟨u, UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu⟩]
  refine Finset.prod_eq_one fun i _ ↦ Units.ext ?_
  simpa using UpperUnitriangularGroup.apply_diag ⟨u, hu⟩ i

/-- **The Whittaker data of `SLₙ₊₁(F)` are indexed by `Fˣ ⧸ (Fˣ)ⁿ⁺¹`**, if every continuous unitary
character of `F` is a shift of the nontrivial continuous character `ψ`. The class of
`∏ⱼ aⱼ ^ (j + 1)` corresponds to the character `u ↦ ψ (∑ⱼ aⱼ uⱼ,ⱼ₊₁)`. -/
noncomputable def specialLinearGroupEquiv (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) :
    Fˣ ⧸ (powMonoidHom (n + 1) : Fˣ →* Fˣ).range ≃
      OfHom (SpecialLinearGroup.toGLContinuousMonoidHom :
        SpecialLinearGroup (Fin (n + 1)) F →ₜ* GL (Fin (n + 1)) F) :=
  (exists_quotient_mulEquiv.choose.symm.toEquiv.trans
    (QuotientGroup.quotientMulEquivOfEq
      (congrArg simpleRootValues (congrArg MonoidHom.range
        coe_toGLContinuousMonoidHom_eq.symm))).toEquiv).trans
    (equivOfIsEmbedding hψ h1 hsurj
      (SpecialLinearGroup.coe_toGLContinuousMonoidHom (n := Fin (n + 1)) (R := F) ▸
        SpecialLinearGroup.isEmbedding_toGL)
      upperUnitriangularGroup_le_range_toGL)

/-- The class of `∏ⱼ aⱼ ^ (j + 1)` corresponds to the Whittaker datum with coefficients `a`. -/
theorem specialLinearGroupEquiv_mk_prod (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) (a : Fin n → Fˣ) :
    specialLinearGroupEquiv hψ h1 hsurj ((∏ j, a j ^ (j + 1 : ℕ) : Fˣ) : Fˣ ⧸ _) =
      ofCoeff hψ h1 upperUnitriangularGroup_le_range_toGL a := by
  rw [← exists_quotient_mulEquiv.choose_spec a, specialLinearGroupEquiv]
  simp only [Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    MulEquiv.symm_apply_apply, QuotientGroup.quotientMulEquivOfEq_mk, equivOfIsEmbedding_mk]

/-- For `SL₂`, the square class of `x` corresponds to the character `u ↦ ψ (x u₀₁)`. -/
theorem specialLinearGroupEquiv_two_mk (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) (x : Fˣ) :
    specialLinearGroupEquiv (n := 1) hψ h1 hsurj (x : Fˣ ⧸ _) =
      ofCoeff hψ h1 upperUnitriangularGroup_le_range_toGL fun _ ↦ x := by
  rw [← specialLinearGroupEquiv_mk_prod hψ h1 hsurj]
  simp

/-- `SLₙ₊₁(K)` has as many Whittaker data as `Kˣ ⧸ (Kˣ)ⁿ⁺¹` has elements, for a nonarchimedean
local field `K`. -/
theorem natCard_specialLinearGroup_localField (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) :
    Nat.card (OfHom (SpecialLinearGroup.toGLContinuousMonoidHom :
      SpecialLinearGroup (Fin (n + 1)) K →ₜ* GL (Fin (n + 1)) K)) =
      Nat.card (Kˣ ⧸ (powMonoidHom (n + 1) : Kˣ →* Kˣ).range) :=
  let ⟨_, hψ, h1⟩ := AddChar.exists_continuous_ne_one K
  (Nat.card_congr (specialLinearGroupEquiv hψ h1
    fun _ ↦ AddChar.exists_eq_mulShift_of_continuous hψ h1)).symm

/-- **`SL₂(K)` has four Whittaker data** for a nonarchimedean local field `K` in which `2` is a unit
of the ring of integers, such as `ℚ_p` for odd `p`. -/
theorem natCard_specialLinearGroup_two_localField (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2 : IsUnit (2 : 𝒪[K])) :
    Nat.card (OfHom (SpecialLinearGroup.toGLContinuousMonoidHom :
      SpecialLinearGroup (Fin 2) K →ₜ* GL (Fin 2) K)) = 4 :=
  (natCard_specialLinearGroup_localField K 1).trans (card_squareClasses_of_isUnit h2)

/-- **`SL₂(ℝ)` has two Whittaker data.** -/
theorem natCard_specialLinearGroup_two_real :
    Nat.card (OfHom (SpecialLinearGroup.toGLContinuousMonoidHom :
      SpecialLinearGroup (Fin 2) ℝ →ₜ* GL (Fin 2) ℝ)) = 2 := by
  rw [← Nat.card_congr (specialLinearGroupEquiv (n := 1) Real.continuous_fourierChar
    Real.fourierChar_ne_one fun _ ↦ Real.exists_eq_mulShift_fourierChar),
    ← natCard_units_quotient_square_real, square_eq_range_powMonoidHom]

/-- `SLₙ₊₁(ℂ)` has exactly one Whittaker datum. -/
theorem natCard_specialLinearGroup_complex (n : ℕ) :
    Nat.card (OfHom (SpecialLinearGroup.toGLContinuousMonoidHom :
      SpecialLinearGroup (Fin (n + 1)) ℂ →ₜ* GL (Fin (n + 1)) ℂ)) = 1 := by
  rw [← Nat.card_congr (specialLinearGroupEquiv continuous_complexTraceChar
    complexTraceChar_ne_one fun _ hχ ↦ (existsUnique_eq_mulShift_complexTraceChar hχ).exists)]
  refine Subgroup.index_eq_one.2 (MonoidHom.range_eq_top.2 fun x ↦ ?_)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) n.succ_pos
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by simpa using hz.symm)
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

end WhittakerDatum

end TauCeti
