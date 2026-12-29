/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.Category

import Mathlib.RingTheory.Regular.LinearMap

/-!
# Regular elements in categories of modules

For a module `M` over a commutative ring `R` and an element `r` regular on `M`, the projection
`M ⟶ M ⧸ r M` in Mathlib's short exact sequence `0 ⟶ M ⟶ M ⟶ M ⧸ r M ⟶ 0`, with first map
multiplication by `r`, is a split epimorphism exactly when `r M = M`
(`IsSMulRegular.isSplitEpi_smulShortComplex_g_iff`).

The first two terms of this sequence are `M` itself, so they are projective when `M` is
(`ModuleCat.smulShortComplex_X₁_projective`, `ModuleCat.smulShortComplex_X₂_projective`).
The first map is `x ↦ r • x` on elements (`ModuleCat.smulShortComplex_f_apply`).
For `M = R` the projection is the homomorphism of algebras `R → R ⧸ r R`
(`ModuleCat.smulShortComplex_self_g`).

A functor between module categories that preserves monomorphisms and carries multiplication by `r`
on `M` to multiplication by `s` carries regularity of `r` on `M` to regularity of `s`
(`IsSMulRegular.moduleCat_obj`).
-/

public section

universe w v u u'

open CategoryTheory Limits Pointwise

namespace ModuleCat

variable {R : Type u} [CommRing R] (M : ModuleCat.{v} R) [Projective M] (r : R)

/-- The first term of `ModuleCat.smulShortComplex M r` is `M`, so it is projective when `M` is. -/
instance smulShortComplex_X₁_projective : Projective (M.smulShortComplex r).X₁ :=
  inferInstanceAs (Projective M)

/-- The middle term of `ModuleCat.smulShortComplex M r` is `M`, so it is projective when `M` is. -/
instance smulShortComplex_X₂_projective : Projective (M.smulShortComplex r).X₂ :=
  inferInstanceAs (Projective M)

omit [Projective M] in
/-- The first map of `ModuleCat.smulShortComplex M r` is multiplication by `r`, on elements. This is
not a `simp` lemma because `ModuleCat.smulShortComplex_f_eq_smul_id` rewrites the left-hand side. -/
theorem smulShortComplex_f_apply (x : M) : (M.smulShortComplex r).f x = r • x := by
  rw [smulShortComplex_f_eq_smul_id]
  exact LinearMap.congr_fun ((hom_smul r (𝟙 M)).trans (congrArg (r • ·) hom_id)) x

/-- For a ring `R` as a module over itself, the quotient map `R ⟶ R ⧸ r • ⊤` of
`ModuleCat.smulShortComplex` is the quotient homomorphism of `R`-algebras. -/
theorem smulShortComplex_self_g :
    ((of R R).smulShortComplex r).g =
      ofHom (Ideal.Quotient.mkₐ R (r • (⊤ : Ideal R))).toLinearMap :=
  hom_ext (LinearMap.ext fun _ ↦ rfl)

end ModuleCat

namespace IsSMulRegular

variable {R : Type u} [CommRing R] {M : ModuleCat.{v} R} {r : R}

/-- If `r` is regular on `M`, the projection `M ⟶ M ⧸ r M` is a split epimorphism exactly when
`r M = M`. -/
theorem isSplitEpi_smulShortComplex_g_iff (hr : IsSMulRegular M r) :
    IsSplitEpi (M.smulShortComplex r).g ↔ r • (⊤ : Submodule R M) = ⊤ := by
  rw [← Submodule.Quotient.subsingleton_iff]
  refine ⟨fun _ ↦ ModuleCat.subsingleton_of_isZero (M := (M.smulShortComplex r).X₃) ?_,
    fun h ↦ ⟨⟨0, (@ModuleCat.isZero_of_subsingleton _ _ (M.smulShortComplex r).X₃ h).eq_of_src
      _ _⟩⟩⟩
  -- A section of `g` vanishes, as `r` kills `M ⧸ r M` and is regular on `M`.
  have hσ : section_ (M.smulShortComplex r).g = 0 := ModuleCat.hom_ext <|
    (hr.linearMap_subsingleton_of_mem_annihilator (QuotSMulTop.mem_annihilator M r)).elim _ _
  -- Hence the identity of `M ⧸ r M`, which factors through the section, vanishes.
  rw [IsZero.iff_id_eq_zero, ← IsSplitEpi.id (M.smulShortComplex r).g, hσ, zero_comp]

/-- Let `F` be a functor between module categories that preserves monomorphisms and carries
multiplication by `r` on `M` to multiplication by `s`. If `r` is regular on `M`, then `s` is
regular on `F(M)`. -/
lemma moduleCat_obj {S : Type u'} [CommRing S] {F : ModuleCat.{v} R ⥤ ModuleCat.{w} S}
    [F.PreservesMonomorphisms] {s : S} (hr : IsSMulRegular M r)
    (hF : F.map (r • 𝟙 M) = s • 𝟙 (F.obj M)) : IsSMulRegular (F.obj M) s := by
  have : Mono (r • 𝟙 M) := (ModuleCat.mono_iff_injective _).2 hr
  exact (ModuleCat.mono_iff_injective (s • 𝟙 (F.obj M))).1 (hF ▸ inferInstance)

end IsSMulRegular
