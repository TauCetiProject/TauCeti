/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.GroupTheory.TriangleGroup.Basic
import Mathlib.Algebra.Field.ZMod
import TauCeti.RepresentationTheory.Homological.GroupCohomology.PresentedGroup
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.TriangleGroup.ProjectiveSpecialLinear
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Sylow
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Restriction of the exceptional adjoint cohomology class of `SL₂(𝔽₅)`

We prove that restriction from `SL₂(𝔽₅)` to any subgroup of order five induces a bijection on
first cohomology with coefficients in the trace-zero adjoint over a commutative `𝔽₅`-algebra.

We prescribe values on the generators of the icosahedral triangle group and verify the four
Fox relations. Pulling the resulting cocycle back to `SL₂(𝔽₅)` gives a cocycle with
prescribed value `V` at `U`. Conjugacy of Sylow subgroups then gives
surjectivity of restriction. Injectivity follows by corestriction since the index is `24`.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemma 3.3.
-/

public section

open Matrix CategoryTheory Representation groupCohomology
open scoped MatrixGroups

namespace TauCeti.SLTwoZModFive

open TriangleGroup

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev adSpace (k : Type*) [CommRing k] := ↥(LinearMap.ker (traceLinearMap (Fin 2) k k))

section TriangleAction

variable (k : Type*) [CommRing k] [Algebra (ZMod 5) k]

private noncomputable def triangleAd : Representation k (TriangleGroup 2 3 5) (adSpace k) :=
  let ρ := adZeroRepresentation (SpecialLinearGroup.mapGL (n := Fin 2) (R := ZMod 5) k)
  let _ : IsTrivial (ρ.comp (Subgroup.center SL(2, ZMod 5)).subtype) :=
    ⟨fun g ↦ adZeroRepresentation_eq_one_of_mem_center _
      ((SpecialLinearGroup.toGL_mem_center_iff _).2
        (TauCeti.SpecialLinear.map_center_le_comap_center 2 (algebraMap (ZMod 5) k) g.property))⟩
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


private def xValue (a b c : k) : adSpace k := ⟨!![a + b - c, 0; 0, -(a + b - c)], by simp⟩
private def yValue (b c : k) : adSpace k := ⟨!![b, b - c; -c, -b], by simp⟩
private def zValue (a b c : k) : adSpace k := ⟨!![a, b; c, -a], by simp⟩

end TriangleAction

-- Mathlib's bundled cocycles and cohomology take the coefficient ring and group
-- in the same universe. Here the group is SL₂(𝔽₅).
variable (k : Type) [CommRing k] [Algebra (ZMod 5) k]

private def triangleValues (a b c : k) : Fin 3 → adSpace k :=
  ![xValue k a b c, yValue k b c, zValue k a b c]

private theorem triangleValues_mem (a b c : k) :
    triangleValues k a b c ∈ ⨅ r ∈ triangleRelators 2 3 5,
      LinearMap.ker (foxMap ((triangleAd k).comp (PresentedGroup.mk _)) r) := by
  let σ := (triangleAd k).comp (PresentedGroup.mk (triangleRelators 2 3 5))
  have hx : σ (FreeGroup.of 0) = triangleAd k (x 2 3 5) :=
    by simp only [σ, MonoidHom.comp_apply, mk_of_zero]
  have hy : σ (FreeGroup.of 1) = triangleAd k (y 2 3 5) :=
    by simp only [σ, MonoidHom.comp_apply, mk_of_one]
  have hz : σ (FreeGroup.of 2) = triangleAd k (z 2 3 5) :=
    by simp only [σ, MonoidHom.comp_apply, mk_of_two]
  have zero_of_matrix (v : adSpace k)
      (hv : (v : Matrix (Fin 2) (Fin 2) k) = !![0, 0; 0, 0]) : v = 0 := by
    apply Subtype.ext
    rw [hv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro r hr
  change foxMap σ r (triangleValues k a b c) = 0
  rw [mem_triangleRelators] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [pow_two, foxMap_mul, foxMap_of, hx]
    apply zero_of_matrix
    simp [triangleValues, triangleAd_x, xValue]
  · simp only [pow_succ', pow_zero, mul_one, foxMap_mul, foxMap_of, hy]
    apply zero_of_matrix
    simp [triangleValues, triangleAd_y, yValue]
    grind
  · simp only [pow_succ', pow_zero, mul_one, foxMap_mul, foxMap_of, hz]
    apply zero_of_matrix
    have h5 : (5 : k) = 0 := by
      rw [← Nat.cast_ofNat, ← map_natCast (algebraMap (ZMod 5) k), CharP.cast_eq_zero, map_zero]
    simp [triangleValues, triangleAd_z, zValue]
    grind
  · simp only [mul_assoc, foxMap_mul, foxMap_of, hz, hy]
    apply zero_of_matrix
    simp [triangleValues, triangleAd_z, triangleAd_y, xValue, yValue, zValue]
    grind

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
  let f := (presentedCocyclesEquiv (triangleAd k)).symm
    ⟨triangleValues k a b c, triangleValues_mem k a b c⟩
  have hf : f (z 2 3 5) = zValue k a b c := by
    rw [← mk_of_two]
    exact presentedCocyclesEquiv_symm_apply_of (triangleAd k)
      ⟨triangleValues k a b c, triangleValues_mem k a b c⟩ 2
  -- Pull the cocycle back along SL₂ → PSL₂ ≃ Δ.
  let q := equivPSLTwoFive.symm.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center SL(2, ZMod 5)))
  have hq : q U = z 2 3 5 := by
    apply equivPSLTwoFive.injective
    simp [q, U, ProjectiveSpecialLinearGroup.upperRightHom_apply]
  let φ : Rep.res q (Rep.of (triangleAd k)) ⟶ Rep.of
      (adZeroRepresentation (SpecialLinearGroup.mapGL (n := Fin 2) (R := ZMod 5) k)) :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ LinearMap.id fun g W ↦ by
      simpa [q] using triangleAd_symm_apply k g W
  refine ⟨groupCohomology.mapCocycles₁ q φ f, ?_⟩
  dsimp only
  rw [groupCohomology.mapCocycles₁_apply]
  simp only [φ, Rep.hom_ofHom, LinearMap.toIntertwiningMap, LinearMap.id_apply]
  rw [hq, hf, hv]

/-- Restriction to any subgroup of order five induces a bijection on `H¹` of the trace-zero
adjoint representation of `SL₂(𝔽₅)` over a commutative `𝔽₅`-algebra. -/
theorem bijective_map_subtype_adZeroRepresentation_of_card_eq_five
    (H : Subgroup SL(2, ZMod 5)) (hH : Nat.card H = 5) :
    Function.Bijective (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype (Rep.of
      (adZeroRepresentation (SpecialLinearGroup.mapGL (n := Fin 2) (R := ZMod 5) k))))) 1) := by
  refine ⟨groupCohomology.map_subtype_injective_of_coprime H (m := 5) ?_ ?_ 1, ?_⟩
  · intro v
    rw [← Nat.cast_smul_eq_nsmul k, ← map_natCast (algebraMap (ZMod 5) k),
      CharP.cast_eq_zero, map_zero, zero_smul]
  · rw [H.index_SL_fin_two_of_natCard_eq (by simpa using hH), Nat.card_zmod]
    decide
  · obtain ⟨s, rfl⟩ := H.exists_zpowers_conj_transvection_eq_of_natCard_eq hH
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
    -- Unfold the identity morphism, subgroup inclusion, pointwise addition and V.
    change d₀₁ToCocycles₁ (Rep.of ρ) (f s) u + f u = V
    rw [d₀₁ToCocycles₁_apply]
    simpa [ρ] using hv.symm

end TauCeti.SLTwoZModFive
