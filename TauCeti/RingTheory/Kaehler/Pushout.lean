/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# Kähler differentials of a pushout

Let `B` and `C` be `A`-algebras and let `D` be their pushout, `D = B ⊗[A] C`, as expressed by
`Algebra.IsPushout A B C D`. Then the differentials of `D` over `A` split into the differentials
relative to the two factors:

`Ω[D⁄A] ≃ Ω[D⁄C] × Ω[D⁄B]`,  `d_A x ↦ (d_C x, d_B x)`.

Since `Ω[D⁄C]` is the base change `D ⊗[B] Ω[B⁄A]` and `Ω[D⁄B]` is `D ⊗[C] Ω[C⁄A]`
(`KaehlerDifferential.tensorKaehlerEquiv`), this is the classical decomposition
`Ω_(B ⊗_A C / A) ≅ (Ω_(B/A) ⊗_A C) ⊕ (B ⊗_A Ω_(C/A))`. The inverse sends `(d_C b, 0)` to `d_A b`
for `b ∈ B` and `(0, d_B c)` to `d_A c` for `c ∈ C`. No flatness or finiteness hypothesis is
needed.

## Main definitions

* `KaehlerDifferential.prodEquivOfIsPushout A B C D`: the `D`-linear equivalence
  `Ω[D⁄A] ≃ Ω[D⁄C] × Ω[D⁄B]`.

## Main results

* `KaehlerDifferential.prodEquivOfIsPushout_apply`: it sends `ω` to the pair of its images
  under `KaehlerDifferential.map A C D D` and `KaehlerDifferential.map A B D D`.
* `KaehlerDifferential.prodEquivOfIsPushout_symm_inl_map`,
  `KaehlerDifferential.prodEquivOfIsPushout_symm_inr_map`: the inverse sends the image of a
  differential of `B` in `Ω[D⁄C]`, respectively of `C` in `Ω[D⁄B]`, to its image in `Ω[D⁄A]`.
* `KaehlerDifferential.bijective_coprod_mapBaseChange`: the base change maps from `D ⊗[B] Ω[B⁄A]`
  and `D ⊗[C] Ω[C⁄A]` together give a bijection onto `Ω[D⁄A]`.

## References

* The Stacks Project, Section 10.131, the module of differentials of a tensor product.
-/

public section

noncomputable section

namespace KaehlerDifferential

open TensorProduct

variable (A B C D : Type*) [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
  [IsScalarTower A B D] [IsScalarTower A C D] [Algebra.IsPushout A B C D]

/-- The map `Ω[D⁄C] × Ω[D⁄B] → Ω[D⁄A]` inverse to the splitting of the differentials of a
pushout: it identifies `Ω[D⁄C]` with `D ⊗[B] Ω[B⁄A]` and `Ω[D⁄B]` with `D ⊗[C] Ω[C⁄A]`, and
maps both to `Ω[D⁄A]` by base change. -/
private def prodToKaehler : Ω[D⁄C] × Ω[D⁄B] →ₗ[D] Ω[D⁄A] :=
  haveI : Algebra.IsPushout A C B D := .symm inferInstance
  (mapBaseChange A B D ∘ₗ (tensorKaehlerEquiv A C B D).symm.toLinearMap).coprod
    (mapBaseChange A C D ∘ₗ (tensorKaehlerEquiv A B C D).symm.toLinearMap)

private theorem prodToKaehler_inl_map (ω : Ω[B⁄A]) :
    prodToKaehler A B C D (map A C B D ω, 0) = map A A B D ω := by
  have : Algebra.IsPushout A C B D := .symm inferInstance
  simp [prodToKaehler]

private theorem prodToKaehler_inr_map (ω : Ω[C⁄A]) :
    prodToKaehler A B C D (0, map A B C D ω) = map A A C D ω := by
  simp [prodToKaehler]

/-- The pair `(d_C x, d_B x)` is sent back to `d_A x` by the map `Ω[D⁄C] × Ω[D⁄B] → Ω[D⁄A]`. -/
private theorem prodToKaehler_D (x : D) :
    prodToKaehler A B C D (KaehlerDifferential.D C D x, KaehlerDifferential.D B D x) =
      KaehlerDifferential.D A D x := by
  induction x using (Algebra.IsPushout.out (R := A) (S := B) (R' := C) (S' := D)).inductionOn with
  | tmul c =>
    have h := prodToKaehler_inr_map A B C D (KaehlerDifferential.D A C c)
    simp only [map_D] at h
    simpa [Derivation.map_algebraMap] using h
  | smul b x ih =>
    have h := prodToKaehler_inl_map A B C D (KaehlerDifferential.D A B b)
    simp only [map_D] at h
    -- By the Leibniz rule `d (b x) = b dx + x db`, where `d_B b = 0`.
    have hpair : (KaehlerDifferential.D C D (b • x), KaehlerDifferential.D B D (b • x)) =
        algebraMap B D b • (KaehlerDifferential.D C D x, KaehlerDifferential.D B D x) +
          x • (KaehlerDifferential.D C D (algebraMap B D b), 0) := by
      ext <;> simp [Algebra.smul_def, Derivation.leibniz]
    rw [hpair, map_add, LinearMap.map_smul, LinearMap.map_smul, ih, h, Algebra.smul_def,
      Derivation.leibniz]
  | add x y hx hy =>
    simp only [map_add, ← hx, ← hy, ← Prod.mk_add_mk]

/-- **Kähler differentials of a pushout.** For a pushout `D = B ⊗[A] C`, the `D`-linear
equivalence `Ω[D⁄A] ≃ Ω[D⁄C] × Ω[D⁄B]` sending `d_A x` to `(d_C x, d_B x)`
(`prodEquivOfIsPushout_D`). Its inverse sends the image of `d_A b` in `Ω[D⁄C]` to `d_A b` for
`b ∈ B` (`prodEquivOfIsPushout_symm_inl_map`) and the image of `d_A c` in `Ω[D⁄B]` to `d_A c` for
`c ∈ C` (`prodEquivOfIsPushout_symm_inr_map`). As `Ω[D⁄C] ≃ D ⊗[B] Ω[B⁄A]` and
`Ω[D⁄B] ≃ D ⊗[C] Ω[C⁄A]` (`KaehlerDifferential.tensorKaehlerEquiv`), this is the decomposition
`Ω_(B ⊗_A C / A) ≅ (Ω_(B/A) ⊗_A C) ⊕ (B ⊗_A Ω_(C/A))`. -/
def prodEquivOfIsPushout : Ω[D⁄A] ≃ₗ[D] Ω[D⁄C] × Ω[D⁄B] :=
  .ofLinearMap ((map A C D D).prod (map A B D D)) (prodToKaehler A B C D)
    (by
      have : Algebra.IsPushout A C B D := .symm inferInstance
      have hBC : (map A C D D).restrictScalars B ∘ₗ map A A B D = map A C B D := by
        ext b; simp
      have hBB : (map A B D D).restrictScalars B ∘ₗ map A A B D = 0 := by
        ext b; simp
      have hCB : (map A B D D).restrictScalars C ∘ₗ map A A C D = map A B C D := by
        ext c; simp
      have hCC : (map A C D D).restrictScalars C ∘ₗ map A A C D = 0 := by
        ext c; simp
      refine LinearMap.prod_ext ((isBaseChange_map A C B D).algHom_ext _ _ fun ω => ?_)
        ((isBaseChange_map A B C D).algHom_ext _ _ fun ω => ?_)
      · simp only [LinearMap.comp_apply, LinearMap.inl_apply, prodToKaehler_inl_map]
        exact Prod.ext (LinearMap.congr_fun hBC ω) (LinearMap.congr_fun hBB ω)
      · simp only [LinearMap.comp_apply, LinearMap.inr_apply, prodToKaehler_inr_map]
        exact Prod.ext (LinearMap.congr_fun hCC ω) (LinearMap.congr_fun hCB ω))
    (by
      ext x
      simp [prodToKaehler_D])

variable {A B C D}

/-- The splitting of the differentials of a pushout sends `ω` to its images in `Ω[D⁄C]` and in
`Ω[D⁄B]`. -/
@[simp]
theorem prodEquivOfIsPushout_apply (ω : Ω[D⁄A]) :
    prodEquivOfIsPushout A B C D ω = (map A C D D ω, map A B D D ω) :=
  (rfl)

/-- The splitting of the differentials of a pushout sends `d_A x` to `(d_C x, d_B x)`. -/
theorem prodEquivOfIsPushout_D (x : D) :
    prodEquivOfIsPushout A B C D (KaehlerDifferential.D A D x) =
      (KaehlerDifferential.D C D x, KaehlerDifferential.D B D x) := by
  simp

/-- The inverse of the splitting sends the image of `ω ∈ Ω[B⁄A]` in `Ω[D⁄C]` to the image of `ω`
in `Ω[D⁄A]`. -/
@[simp]
theorem prodEquivOfIsPushout_symm_inl_map (ω : Ω[B⁄A]) :
    (prodEquivOfIsPushout A B C D).symm (map A C B D ω, 0) = map A A B D ω :=
  prodToKaehler_inl_map A B C D ω

/-- The inverse of the splitting sends the image of `ω ∈ Ω[C⁄A]` in `Ω[D⁄B]` to the image of `ω`
in `Ω[D⁄A]`. -/
@[simp]
theorem prodEquivOfIsPushout_symm_inr_map (ω : Ω[C⁄A]) :
    (prodEquivOfIsPushout A B C D).symm (0, map A B C D ω) = map A A C D ω :=
  prodToKaehler_inr_map A B C D ω

variable (A B C D) in
/-- For a pushout `D = B ⊗[A] C`, the base change maps
`(D ⊗[B] Ω[B⁄A]) × (D ⊗[C] Ω[C⁄A]) → Ω[D⁄A]` are together bijective. -/
theorem bijective_coprod_mapBaseChange :
    Function.Bijective ((mapBaseChange A B D).coprod (mapBaseChange A C D)) := by
  have : Algebra.IsPushout A C B D := .symm inferInstance
  have h : (mapBaseChange A B D).coprod (mapBaseChange A C D) =
      (prodEquivOfIsPushout A B C D).symm.toLinearMap ∘ₗ
        ((tensorKaehlerEquiv A C B D).prodCongr (tensorKaehlerEquiv A B C D)).toLinearMap := by
    refine LinearMap.prod_ext ?_ ?_ <;> refine TauCeti.kaehlerBaseChange_linearMap_ext fun x ↦ ?_
    · simpa using
        (prodEquivOfIsPushout_symm_inl_map (C := C) (D := D) (KaehlerDifferential.D A B x)).symm
    · simpa using
        (prodEquivOfIsPushout_symm_inr_map (B := B) (D := D) (KaehlerDifferential.D A C x)).symm
  rw [h]
  exact (LinearEquiv.trans _ (prodEquivOfIsPushout A B C D).symm).bijective

end KaehlerDifferential
