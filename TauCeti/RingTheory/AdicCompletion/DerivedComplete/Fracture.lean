/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Localization
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.CategoryTheory.ObjectProperty.Reflective
import TauCeti.CategoryTheory.Preadditive.IsIso
import TauCeti.CategoryTheory.Triangulated.Biproduct
import TauCeti.CategoryTheory.Triangulated.Orthogonal.HomotopyCartesian
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Invertible

/-!
# The fracture square of derived completions

Let `A` be a commutative ring, and let `S`, `T` and `U` be multiplicative subsets of `A`. Suppose
that the elements of `S` and of `T` divide elements of `U`, and that the elements of `U` divide
elements of `S ⊔ T`. For instance, `S` and `T` can be the powers of `f` and `g`, and `U` the powers
of `f * g`. Write `L_S` for the derived completion at `S`. Then for every `M` in `D(A)` the square

```
L_U M ⟶ L_S M
  |        |
  v        v
L_T M ⟶ L_T (L_S M)
```

is homotopy cartesian: it gives a distinguished triangle
`L_U M ⟶ L_S M ⊞ L_T M ⟶ L_T (L_S M) ⟶ (L_U M)⟦1⟧`
(`TauCeti.exists_distTriang_derivedCompletionAt`). This is descent for the cover of a closed subset
by two closed subsets. Its horizontal maps are local at `S`, its vertical maps are local at `T`, and
a morphism that is local at `S` and at `T` is local at `U`, so the general criterion
`CategoryTheory.Pretriangulated.exists_distTriang_of_isLocal` applies.

Conversely, derived complete objects and their morphisms can be glued. An object `E₁` that is
derived complete at `S`, an object `E₂` that is derived complete at `T`, and an identification of
`L_S E₂` with `L_T E₁`, given as a map `E₂ ⟶ L_T E₁` that is local at `S`, come from an object that
is derived complete at `U` (`TauCeti.exists_derivedCompleteAt_of_isLocal`). Morphisms to `L_S N` and
to `L_T N` that agree on the overlap come from a morphism to `L_U N`
(`TauCeti.exists_hom_derivedCompletionAt`, `TauCeti.exists_derivedCompletionAt_hom`). It is unique
if there are no maps of degree `-1` to the overlap
(`TauCeti.hom_derivedCompletionAt_ext_of_comp_derivedCompletionAtMap`); in general the choice of a
homotopy on the overlap matters, which `D(A)` does not record.

For a finite family of multiplicative subsets whose overlaps vanish, the derived completion at their
join is the direct sum of the derived completions
(`TauCeti.isIso_biproduct_lift_derivedCompletionAtMap_app`).

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2.1, for the use of
  such squares along the factorization of `q ^ m - 1` into cyclotomic polynomials.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory Pretriangulated

universe w u

namespace TauCeti

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

section Pair

variable {S T U : Submonoid A} (hS : S ≤ U.saturation.toSubmonoid)
  (hT : T ≤ U.saturation.toSubmonoid)

/-- The square of derived completions commutes. -/
@[reassoc]
theorem derivedCompletionAtMap_app_comp_derivedCompletionAtUnit_app
    (M : DerivedCategory (ModuleCat.{u} A)) :
    (derivedCompletionAtMap hS).app M ≫
        (derivedCompletionAtUnit T).app ((derivedCompletionAt S).obj M) =
      (derivedCompletionAtMap hT).app M ≫
        (derivedCompletionAt T).map ((derivedCompletionAtUnit S).app M) := by
  refine derivedCompletionAt_hom_ext (derivedCompleteAt_mono_of_le_saturation hT _
    (derivedCompleteAt_derivedCompletionAt_obj T _)) ?_
  exact (derivedCompletionAtUnit_app_comp_derivedCompletionAtMap_app_assoc hS M _).trans
    (((derivedCompletionAtUnit T).naturality ((derivedCompletionAtUnit S).app M)).trans
      (derivedCompletionAtUnit_app_comp_derivedCompletionAtMap_app_assoc hT M _).symm)

variable (S T) in
/-- The derived completion at `T` of the unit of the derived completion at `S` exhibits its target
as the derived completion at `S` of its source. -/
theorem isLocal_derivedCompletionAt_map_derivedCompletionAtUnit_app
    (M : DerivedCategory (ModuleCat.{u} A)) :
    (derivedCompleteAt S).isLocal
      ((derivedCompletionAt T).map ((derivedCompletionAtUnit S).app M)) :=
  ObjectProperty.isLocal_reflector_map_unit_app (derivedCompleteAt T) (derivedCompleteAt S)
    (fun _ hN ↦ derivedCompleteAt_derivedCompletionAt_obj_of_derivedCompleteAt S T hN) M

variable (hU : U ≤ (S ⊔ T).saturation.toSubmonoid)

include hU in
/-- **The fracture square.** If the elements of `S` and `T` divide elements of `U`, and the elements
of `U` divide elements of `S ⊔ T`, then the derived completion of `M` at `U` is the homotopy
pullback of its derived completions at `S` and at `T` over the iterated derived completion. -/
theorem exists_distTriang_derivedCompletionAt (M : DerivedCategory (ModuleCat.{u} A)) :
    ∃ δ, Triangle.mk
      (biprod.lift ((derivedCompletionAtMap hS).app M) ((derivedCompletionAtMap hT).app M))
      (biprod.desc ((derivedCompletionAtUnit T).app ((derivedCompletionAt S).obj M))
        (-(derivedCompletionAt T).map ((derivedCompletionAtUnit S).app M))) δ ∈ distTriang _ :=
  exists_distTriang_of_isLocal
    (fun _ _ _ hf N hN ↦ isLocal_derivedCompleteAt_sup_iff.2 hf N
      (derivedCompleteAt_mono_of_le_saturation hU N hN))
    (derivedCompleteAt_derivedCompletionAt_obj U M)
    (derivedCompleteAt_mono_of_le_saturation hS _ (derivedCompleteAt_derivedCompletionAt_obj S M))
    (derivedCompleteAt_mono_of_le_saturation hT _ (derivedCompleteAt_derivedCompletionAt_obj T M))
    (derivedCompleteAt_mono_of_le_saturation hT _ (derivedCompleteAt_derivedCompletionAt_obj T _))
    (isLocal_derivedCompletionAtMap_app hS M) (isLocal_derivedCompletionAtMap_app hT M)
    (isLocal_derivedCompletionAtUnit_app T _)
    (isLocal_derivedCompletionAt_map_derivedCompletionAtUnit_app S T M)
    (derivedCompletionAtMap_app_comp_derivedCompletionAtUnit_app hS hT M)

include hS hT in
/-- **Gluing derived complete objects.** Let `E₁` be derived complete at `S` and `E₂` derived
complete at `T`, and let `d` be a map from `E₂` to the derived completion of `E₁` at `T` that
exhibits its target as the derived completion of `E₂` at `S`. Then there is an object `E`, derived
complete at `U`, whose derived completions at `S` and `T` are `E₁` and `E₂`, glued along `d`. -/
theorem exists_derivedCompleteAt_of_isLocal {E₁ E₂ : DerivedCategory (ModuleCat.{u} A)}
    (hE₁ : derivedCompleteAt S E₁) (hE₂ : derivedCompleteAt T E₂)
    (d : E₂ ⟶ (derivedCompletionAt T).obj E₁) (hd : (derivedCompleteAt S).isLocal d) :
    ∃ (E : DerivedCategory (ModuleCat.{u} A)) (a : E ⟶ E₁) (b : E ⟶ E₂),
      derivedCompleteAt U E ∧ (derivedCompleteAt S).isLocal a ∧ (derivedCompleteAt T).isLocal b ∧
        a ≫ (derivedCompletionAtUnit T).app E₁ = b ≫ d := by
  obtain ⟨E, k, δ, h⟩ := distinguished_cocone_triangle₁
    (biprod.desc ((derivedCompletionAtUnit T).app E₁) (-d))
  have h₀ : k ≫ biprod.desc ((derivedCompletionAtUnit T).app E₁) (-d) = 0 :=
    comp_distTriang_mor_zero₁₂ _ h
  refine ⟨E, k ≫ biprod.fst, k ≫ biprod.snd, ?_, isLocal_comp_biprod_fst h ?_,
    isLocal_comp_biprod_snd h ?_, ?_⟩
  · exact ObjectProperty.ext_of_isTriangulatedClosed₁ (derivedCompleteAt U) _ h
      ((derivedCompleteAt U).prop_biprod_of_isClosedUnderBinaryProducts
        (derivedCompleteAt_mono_of_le_saturation hS _ hE₁)
        (derivedCompleteAt_mono_of_le_saturation hT _ hE₂))
      (derivedCompleteAt_mono_of_le_saturation hT _
        (derivedCompleteAt_derivedCompletionAt_obj T _))
  · simpa using (derivedCompleteAt S).isLocal.comp_mem _ _ hd
      (ObjectProperty.isLocal_of_isIso _ (-𝟙 _))
  · simpa using isLocal_derivedCompletionAtUnit_app T E₁
  · rw [← sub_eq_zero, ← h₀, biprod.desc_eq]
    simp [sub_eq_add_neg]

include hU in
/-- **Gluing morphisms.** Two morphisms from `X` to the derived completions of `N` at `S` and at `T`
that agree on the overlap are the restrictions of a morphism from `X` to the derived completion of
`N` at `U`. -/
theorem exists_hom_derivedCompletionAt {X N : DerivedCategory (ModuleCat.{u} A)}
    (f₁ : X ⟶ (derivedCompletionAt S).obj N) (f₂ : X ⟶ (derivedCompletionAt T).obj N)
    (h : f₁ ≫ (derivedCompletionAtUnit T).app ((derivedCompletionAt S).obj N) =
      f₂ ≫ (derivedCompletionAt T).map ((derivedCompletionAtUnit S).app N)) :
    ∃ f : X ⟶ (derivedCompletionAt U).obj N,
      f ≫ (derivedCompletionAtMap hS).app N = f₁ ∧ f ≫ (derivedCompletionAtMap hT).app N = f₂ := by
  obtain ⟨δ, hN⟩ := exists_distTriang_derivedCompletionAt hS hT hU N
  obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hN (biprod.lift f₁ f₂) (by
    simpa [← sub_eq_add_neg, sub_eq_zero] using h)
  dsimp only [Triangle.mk_mor₁] at hf
  exact ⟨f, by simpa using (congrArg (· ≫ biprod.fst) hf).symm,
    by simpa using (congrArg (· ≫ biprod.snd) hf).symm⟩

include hU in
/-- **Gluing morphisms between completions.** Morphisms between the derived completions of `M` and
`N` at `S` and at `T` that agree on the overlap are the restrictions of a morphism between their
derived completions at `U`. -/
theorem exists_derivedCompletionAt_hom {M N : DerivedCategory (ModuleCat.{u} A)}
    (f₁ : (derivedCompletionAt S).obj M ⟶ (derivedCompletionAt S).obj N)
    (f₂ : (derivedCompletionAt T).obj M ⟶ (derivedCompletionAt T).obj N)
    (h : (derivedCompletionAt T).map ((derivedCompletionAtUnit S).app M) ≫
        (derivedCompletionAt T).map f₁ =
      f₂ ≫ (derivedCompletionAt T).map ((derivedCompletionAtUnit S).app N)) :
    ∃ f : (derivedCompletionAt U).obj M ⟶ (derivedCompletionAt U).obj N,
      f ≫ (derivedCompletionAtMap hS).app N = (derivedCompletionAtMap hS).app M ≫ f₁ ∧
        f ≫ (derivedCompletionAtMap hT).app N = (derivedCompletionAtMap hT).app M ≫ f₂ := by
  have hn : f₁ ≫ (derivedCompletionAtUnit T).app ((derivedCompletionAt S).obj N) =
      (derivedCompletionAtUnit T).app ((derivedCompletionAt S).obj M) ≫
        (derivedCompletionAt T).map f₁ :=
    (derivedCompletionAtUnit T).naturality f₁
  refine exists_hom_derivedCompletionAt hS hT hU _ _ ?_
  rw [Category.assoc, hn, ← Category.assoc,
    derivedCompletionAtMap_app_comp_derivedCompletionAtUnit_app hS hT, Category.assoc, h,
    Category.assoc]

include hU in
/-- Two maps to the derived completion at `U` with the same composites to the derived completions at
`S` and at `T` are equal, provided that every map to the overlap term from the shift by `1` of their
source vanishes. -/
theorem hom_derivedCompletionAt_ext_of_comp_derivedCompletionAtMap
    {X M : DerivedCategory (ModuleCat.{u} A)}
    (h₀ : ∀ φ : X⟦(1 : ℤ)⟧ ⟶ (derivedCompletionAt T).obj ((derivedCompletionAt S).obj M), φ = 0)
    {f g : X ⟶ (derivedCompletionAt U).obj M}
    (h₁ : f ≫ (derivedCompletionAtMap hS).app M = g ≫ (derivedCompletionAtMap hS).app M)
    (h₂ : f ≫ (derivedCompletionAtMap hT).app M = g ≫ (derivedCompletionAtMap hT).app M) :
    f = g := by
  obtain ⟨δ, h⟩ := exists_distTriang_derivedCompletionAt hS hT hU M
  have hfg : (f - g) ≫ biprod.lift ((derivedCompletionAtMap hS).app M)
      ((derivedCompletionAtMap hT).app M) = 0 := by
    ext <;> simp [h₁, h₂]
  obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₁ _ h ((f - g)⟦(1 : ℤ)⟧') (by
    dsimp only [Triangle.mk_mor₁]
    rw [← Functor.map_comp, hfg, Functor.map_zero])
  rw [← sub_eq_zero, ← (shiftFunctor _ (1 : ℤ)).map_eq_zero_iff, hφ, h₀ φ, zero_comp]

end Pair

/-- **The product decomposition.** Let `S i` be finitely many multiplicative subsets whose elements
divide elements of `U`. Suppose that the derived completion of `M` at `U` is derived complete at the
join of the `S i`; this holds for every `M` if the elements of `U` divide elements of that join. If
the iterated derived completions of `M` at `S j` and then at `S i` vanish for `i ≠ j`, then the
derived completion of `M` at `U` is the direct sum of its derived completions at the `S i`. -/
theorem isIso_biproduct_lift_derivedCompletionAtMap_app {ι : Type*} [Finite ι]
    {S : ι → Submonoid A} {U : Submonoid A} (hS : ∀ i, S i ≤ U.saturation.toSubmonoid)
    {M : DerivedCategory (ModuleCat.{u} A)}
    (hM : derivedCompleteAt (⨆ i, S i) ((derivedCompletionAt U).obj M))
    (h : ∀ i j, i ≠ j →
      IsZero ((derivedCompletionAt (S i)).obj ((derivedCompletionAt (S j)).obj M))) :
    IsIso (biproduct.lift fun i ↦ (derivedCompletionAtMap (hS i)).app M) := by
  have hX : derivedCompleteAt (⨆ i, S i) (⨁ fun i ↦ (derivedCompletionAt (S i)).obj M) :=
    (derivedCompleteAt _).prop_of_iso (biproduct.isoProduct _).symm <|
      (derivedCompleteAt _).prop_pi _ fun i ↦ derivedCompleteAt_mono (le_iSup S i) _
        (derivedCompleteAt_derivedCompletionAt_obj (S i) M)
  -- The map is local at every `S i`: so are its `i`-th component and the projection to it.
  refine ((derivedCompleteAt _).isLocal_iff_isIso _ hM hX).1
    (isLocal_derivedCompleteAt_iSup_iff.2 fun i ↦ ?_)
  refine (derivedCompleteAt (S i)).isLocal.of_postcomp _ (biproduct.π _ i)
    (ObjectProperty.isLocal_biproduct_π fun j hj ↦
      isZero_derivedCompletionAt_obj_iff.1 (h i j hj.symm)) ?_
  rw [biproduct.lift_π]
  exact isLocal_derivedCompletionAtMap_app (hS i) M

end TauCeti
