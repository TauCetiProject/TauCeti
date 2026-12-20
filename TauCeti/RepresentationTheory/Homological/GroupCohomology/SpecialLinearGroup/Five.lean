/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.TriangleGroup.ProjectiveSpecialLinear
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Restriction of the exceptional adjoint cohomology class of `SL₂(𝔽₅)`

We prove that restriction from `SL₂(𝔽₅)` to any subgroup of order five induces a bijection on
first cohomology with coefficients in the trace-zero adjoint over a commutative `𝔽₅`-algebra.

We lift the adjoint action to an affine action of the icosahedral triangle group. The translation
at the upper transvection `U` can be any trace-zero matrix `V`. We give translations at the other
two generators for which all four triangle relations hold. Pulling the action back to `SL₂(𝔽₅)`
gives a cocycle with prescribed value `V` at `U`. Conjugacy of Sylow subgroups then gives
surjectivity of restriction. Injectivity follows by corestriction since the index is `24`.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemma 3.3.
-/

public section

open Matrix CategoryTheory Representation groupCohomology
open scoped MatrixGroups

namespace TauCeti

open TriangleGroup

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev adSpace (k : Type*) [CommRing k] := ↥(LinearMap.ker (traceLinearMap (Fin 2) k k))

section AffineAction

variable (k : Type*) [CommRing k] [Algebra (ZMod 5) k]

private noncomputable def triangleAd : Representation k (TriangleGroup 2 3 5) (adSpace k) :=
  let ρ := adZeroRepresentation (SpecialLinearGroup.mapGL (n := Fin 2) (R := ZMod 5) k)
  let _ : IsTrivial (ρ.comp (Subgroup.center SL(2, ZMod 5)).subtype) :=
    ⟨fun g ↦ by
      refine LinearMap.ext fun W ↦ Subtype.ext ?_
      rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp g.property with h | h <;>
        simp [ρ, h]⟩
  (ρ.ofQuotient (Subgroup.center SL(2, ZMod 5))).comp equivPSLTwoFive.toMonoidHom

private theorem triangleAd_symm_apply (g : SL(2, ZMod 5)) (W : adSpace k) :
    triangleAd k (equivPSLTwoFive.symm g) W =
      adZeroRepresentation (SpecialLinearGroup.mapGL (n := Fin 2) (R := ZMod 5) k) g W := by
  simp [triangleAd]

private theorem triangleAd_x (W : adSpace k) :
    (triangleAd k (x 2 3 5) W : Matrix (Fin 2) (Fin 2) k) =
      !![0, -1; 1, 0] * (W : Matrix (Fin 2) (Fin 2) k) * !![0, 1; -1, 0] := by
  simp [triangleAd, ← map_inv, SpecialLinearGroup.coe_mapGL_fin_two,
    -SpecialLinearGroup.mapGL_coe_matrix]

private theorem triangleAd_y (W : adSpace k) :
    (triangleAd k (y 2 3 5) W : Matrix (Fin 2) (Fin 2) k) =
      !![1, 1; -1, 0] * (W : Matrix (Fin 2) (Fin 2) k) * !![0, -1; 1, 1] := by
  simp [triangleAd, ← map_inv, SpecialLinearGroup.coe_mapGL_fin_two,
    -SpecialLinearGroup.mapGL_coe_matrix]

private theorem triangleAd_z (W : adSpace k) :
    (triangleAd k (z 2 3 5) W : Matrix (Fin 2) (Fin 2) k) =
      !![1, 1; 0, 1] * (W : Matrix (Fin 2) (Fin 2) k) * !![1, -1; 0, 1] := by
  simp [triangleAd, ProjectiveSpecialLinearGroup.upperRightHom_apply, ← map_inv,
    SpecialLinearGroup.coe_mapGL_fin_two,
    -SpecialLinearGroup.mapGL_coe_matrix]

private noncomputable def triangleShift (g : TriangleGroup 2 3 5) (v : adSpace k) :
    adSpace k ≃ᵃ[k] adSpace k :=
  AffineEquiv.ofLinearEquiv
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k (adSpace k)
      ((triangleAd k).asGroupHom g)) 0 v

private theorem triangleShift_apply (g : TriangleGroup 2 3 5) (v w : adSpace k) :
    triangleShift k g v w = triangleAd k g w + v := by
  simp [triangleShift, LinearMap.GeneralLinearGroup.generalLinearEquiv, asGroupHom_apply]

private theorem triangleShift_mul (g h : TriangleGroup 2 3 5) (v w : adSpace k) :
    triangleShift k g v * triangleShift k h w =
      triangleShift k (g * h) (triangleAd k g w + v) := by
  apply AffineEquiv.ext
  intro t
  simp [triangleShift_apply, mul_apply_eq_comp, add_assoc]

private theorem triangleShift_eq_one (v : adSpace k)
    (hv : (v : Matrix (Fin 2) (Fin 2) k) = !![0, 0; 0, 0]) :
    triangleShift k 1 v = 1 := by
  have h : v = 0 := by
    apply Subtype.ext
    rw [hv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact AffineEquiv.ext fun t ↦ by simp [triangleShift_apply, h]

private def xValue (a b c : k) : adSpace k := ⟨!![a + b - c, 0; 0, -(a + b - c)], by simp⟩
private def yValue (b c : k) : adSpace k := ⟨!![b, b - c; -c, -b], by simp⟩
private def zValue (a b c : k) : adSpace k := ⟨!![a, b; c, -a], by simp⟩

private theorem triangleShift_x_pow (a b c : k) :
    triangleShift k (x 2 3 5) (xValue k a b c) ^ 2 = 1 := by
  rw [pow_two, triangleShift_mul, ← pow_two, x_pow]
  apply triangleShift_eq_one
  simp [triangleAd_x, xValue]

private theorem triangleShift_y_pow (b c : k) :
    triangleShift k (y 2 3 5) (yValue k b c) ^ 3 = 1 := by
  simp only [pow_succ', pow_zero, mul_one, triangleShift_mul]
  rw [← pow_two, ← pow_succ', y_pow]
  apply triangleShift_eq_one
  simp [triangleAd_y, yValue]
  grind

private theorem triangleShift_z_pow (a b c : k) :
    triangleShift k (z 2 3 5) (zValue k a b c) ^ 5 = 1 := by
  simp only [pow_succ', pow_zero, mul_one, triangleShift_mul]
  rw [← pow_two, ← pow_succ', ← pow_succ', ← pow_succ', z_pow]
  apply triangleShift_eq_one
  have h5 : (5 : k) = 0 := by
    rw [← Nat.cast_ofNat, ← map_natCast (algebraMap (ZMod 5) k), CharP.cast_eq_zero, map_zero]
  simp [triangleAd_z, zValue]
  grind

private theorem triangleShift_zyx (a b c : k) :
    triangleShift k (z 2 3 5) (zValue k a b c) * triangleShift k (y 2 3 5) (yValue k b c) *
      triangleShift k (x 2 3 5) (xValue k a b c) = 1 := by
  rw [mul_assoc, triangleShift_mul, triangleShift_mul, ← mul_assoc, z_mul_y_mul_x]
  apply triangleShift_eq_one
  simp [triangleAd_z, triangleAd_y, xValue, yValue, zValue]
  grind

end AffineAction

-- Mathlib's bundled cocycles and cohomology take the coefficient ring and group
-- in the same universe. Here the group is SL₂(𝔽₅).
variable (k : Type) [CommRing k] [Algebra (ZMod 5) k]

/-- Every trace-zero matrix occurs as the value at the upper transvection of a one-cocycle
on `SL₂(𝔽₅)` with coefficients in the trace-zero adjoint over `k`. -/
theorem surjective_cocycles₁_apply_adZeroRepresentation_transvection :
    Function.Surjective fun f : cocycles₁ (Rep.of
        (adZeroRepresentation (SpecialLinearGroup.mapGL (n := Fin 2) (R := ZMod 5) k))) ↦
      f (SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (1 : ZMod 5)) := by
  let U := SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (1 : ZMod 5)
  intro V
  obtain ⟨a, b, c, d, hV⟩ : ∃ a b c d : k, (V : Matrix (Fin 2) (Fin 2) k) = !![a, b; c, d] :=
    ⟨_, _, _, _, eta_fin_two _⟩
  have htr : trace (V : Matrix (Fin 2) (Fin 2) k) = 0 := V.property
  rw [hV, trace_fin_two_of] at htr
  have hv : zValue k a b c = V := by
    apply Subtype.ext
    rw [hV, eq_neg_of_add_eq_zero_right htr]
    simp [zValue]
  -- The three affine transformations obey the triangle relations.
  let φ := TriangleGroup.lift (triangleShift k (x 2 3 5) (xValue k a b c))
    (triangleShift k (y 2 3 5) (yValue k b c)) (triangleShift k (z 2 3 5) (zValue k a b c))
    (triangleShift_x_pow k a b c) (triangleShift_y_pow k b c) (triangleShift_z_pow k a b c)
    (triangleShift_zyx k a b c)
  have hl : AffineEquiv.linearHom.comp φ =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k (adSpace k)).toMonoidHom.comp
        (triangleAd k).asGroupHom := by
    apply TriangleGroup.hom_ext <;> simp [φ, triangleShift]
  have happ (g : TriangleGroup 2 3 5) (W : adSpace k) :
      φ g W = triangleAd k g W + φ g 0 := by
    have h := DFunLike.congr_fun hl g
    simp only [MonoidHom.comp_apply, AffineEquiv.linearHom_apply, MulEquiv.coe_toMonoidHom] at h
    simpa [h, asGroupHom_apply] using (φ g).map_vadd 0 W
  -- Pull the translation part back along SL₂ → PSL₂ ≃ Δ.
  let q := equivPSLTwoFive.symm.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center SL(2, ZMod 5)))
  have hq : q U = z 2 3 5 := by
    apply equivPSLTwoFive.injective
    simp [q, U, ProjectiveSpecialLinearGroup.upperRightHom_apply]
  refine ⟨⟨fun g ↦ φ (q g) 0, (mem_cocycles₁_iff _).2 fun g h ↦ ?_⟩, ?_⟩
  · rw [map_mul, map_mul, AffineEquiv.coe_mul, Function.comp_apply, happ]
    simp [q, triangleAd_symm_apply]
  · suffices φ (q U) 0 = V from this
    rw [hq]
    simp [φ, triangleShift_apply, hv]

private theorem index_of_card_five (H : Subgroup SL(2, ZMod 5)) (hH : Nat.card H = 5) :
    H.index = 24 := by
  have h := H.index_mul_card
  rw [hH, natCard_SL_fin_two_zmod] at h
  omega

private theorem exists_conj_of_card_five (H : Subgroup SL(2, ZMod 5)) (hH : Nat.card H = 5) :
    ∃ g : SL(2, ZMod 5), Subgroup.zpowers
      (g * SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (1 : ZMod 5) * g⁻¹) = H := by
  let U := SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (1 : ZMod 5)
  have hU : Nat.card (Subgroup.zpowers U) = 5 := by
    rw [Nat.card_zpowers]
    unfold U
    apply orderOf_eq_prime
    · rw [SpecialLinearGroup.transvection_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
        SpecialLinearGroup.transvection_coeff_zero]
    · rw [Ne, SpecialLinearGroup.transvection_eq_one_iff]
      decide
  let P (S : Subgroup SL(2, ZMod 5)) (hS : Nat.card S = 5) : Sylow 5 SL(2, ZMod 5) :=
    (IsPGroup.of_card (p := 5) (n := 1) (by simpa using hS : Nat.card S = 5 ^ 1)).toSylow
      (by rw [index_of_card_five S hS]; decide)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ZMod 5) (P _ hU) (P H hH)
  refine ⟨g, ?_⟩
  rw [← MulAut.conj_apply g U, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers]
  exact congrArg Sylow.toSubgroup hg

/-- Restriction to any subgroup of order five induces a bijection on `H¹` of the trace-zero
adjoint representation of `SL₂(𝔽₅)` over a commutative `𝔽₅`-algebra. -/
theorem bijective_map_subtype_adZeroRepresentation_of_card_five
    (H : Subgroup SL(2, ZMod 5)) (hH : Nat.card H = 5) :
    Function.Bijective (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype (Rep.of
      (adZeroRepresentation (SpecialLinearGroup.mapGL (n := Fin 2) (R := ZMod 5) k))))) 1) := by
  refine ⟨groupCohomology.map_subtype_injective_of_coprime H (m := 5) ?_ ?_ 1, ?_⟩
  · intro v
    rw [← Nat.cast_smul_eq_nsmul k, ← map_natCast (algebraMap (ZMod 5) k),
      CharP.cast_eq_zero, map_zero, zero_smul]
  · rw [index_of_card_five H hH]
    decide
  · obtain ⟨s, rfl⟩ := exists_conj_of_card_five H hH
    intro ξ
    refine H1_induction_on ξ fun c ↦ ?_
    let ρ := adZeroRepresentation (SpecialLinearGroup.mapGL (n := Fin 2) (R := ZMod 5) k)
    let U := SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (1 : ZMod 5)
    let u := s * U * s⁻¹
    let V := c ⟨u, Subgroup.mem_zpowers u⟩
    obtain ⟨f, hf⟩ := surjective_cocycles₁_apply_adZeroRepresentation_transvection k (ρ s⁻¹ V)
    -- Conjugation changes the cocycle by a coboundary.
    refine ⟨H1π _ (d₀₁ToCocycles₁ _ (f s) + f), ?_⟩
    rw [H1π_comp_map_apply]
    apply congrArg (H1π _)
    have hs : Subgroup.closure {(⟨u, Subgroup.mem_zpowers u⟩ : Subgroup.zpowers u)} = ⊤ := by
      rw [← Subgroup.zpowers_eq_closure, Subgroup.zpowers_mk_self_eq_top]
    refine cocycles₁_ext_of_closure_eq_top hs ?_
    rintro _ rfl
    rw [groupCohomology.mapCocycles₁_apply]
    have hv := cocycles₁_map_inv_mul_mul f s u
    have hu : s⁻¹ * u * s = U := by unfold u; group
    dsimp only at hf
    rw [hu, hf] at hv
    suffices d₀₁ToCocycles₁ (Rep.of ρ) (f s) u + f u = V from this
    rw [d₀₁ToCocycles₁_apply]
    simpa [ρ] using hv.symm

end TauCeti
