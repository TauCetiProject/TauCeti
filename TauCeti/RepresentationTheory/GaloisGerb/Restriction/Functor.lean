/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Category
public import TauCeti.RepresentationTheory.GaloisGerb.Restriction.Basic

/-!
# Restriction functor for gerb representations

For a homomorphism over the common quotient inducing the dual of an intertwining map on
bands, `Representation.IntertwiningMap.gerbRepRestrictFunctor` restricts representations
in the opposite direction. Morphisms retain their underlying linear maps even when weights merge.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §2.8, p. 9.
-/

public section

open CategoryTheory TauCeti GroupExtension

namespace Representation.IntertwiningMap

universe v

variable {F K X Y E D : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup X] [AddCommGroup Y] [Group E] [Group D] [DecidableEq X] [DecidableEq Y]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    {T : GroupExtension (Multiplicative Y →* Kˣ) D (K ≃ₐ[F] K)}
    {ρ : Representation ℤ (K ≃ₐ[F] K) X} {τ : Representation ℤ (K ≃ₐ[F] K) Y}

/-- Restrict along a homomorphism over the common quotient inducing the dual of `f`
on the bands. A weight-preserving morphism preserves the coarsened grading. -/
-- The evaluation rule identifies the restricted carrier with the original vector space.
@[expose] noncomputable def gerbRepRestrictFunctor
    (f : Representation.IntertwiningMap τ ρ) (φ : E →* D)
    (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative)) :
    GerbRep.{_, _, _, _, v} T τ ⥤ GerbRep.{_, _, _, _, v} S ρ := by
  letI := MulSemiringAction.compHom K T.rightHom
  letI := MulSemiringAction.compHom K S.rightHom
  have hφ : ∀ (a : E) (c : K), a • c = φ a • c := fun a c ↦ by
    rw [MulAction.compHom_smul_def S.rightHom, MulAction.compHom_smul_def T.rightHom, hq]
  refine
    { obj := fun V ↦ V.restrict f φ hq hb
      map := fun {V W} u ↦ ⟨(EquivariantModuleCat.restrict hφ).map u.hom, ?_⟩
      map_id := fun V ↦
        GerbRep.hom_ext ((EquivariantModuleCat.restrict hφ).map_id V.toEquivariant)
      map_comp := fun u w ↦
        GerbRep.hom_ext ((EquivariantModuleCat.restrict hφ).map_comp u.hom w.hom) }
  intro i x hx
  have hu : LinearMap.IsHomogeneous u.hom.hom V.grading.piece W.grading.piece 0 := by
    apply LinearMap.isHomogeneous_def.mpr
    intro j y hy
    rw [add_zero]
    exact u.mapsTo j hy
  rw [GerbRep.restrict_piece] at hx ⊢
  -- The restricted morphism projects to the same linear map by the definition
  -- of EquivariantModuleCat.restrict. Its evaluation lemma uses restrictAddEquiv.
  change u.hom.hom x ∈ coarsenGrading W.grading.piece f i
  simpa only [add_zero] using (hu.coarsenGrading_zero f).map_mem (p := i) hx

variable
    (f : Representation.IntertwiningMap τ ρ) (φ : E →* D)
    (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative))

/-- On objects the functor uses the restricted action and the coarsened grading. -/
@[simp] theorem gerbRepRestrictFunctor_obj (V : GerbRep T τ) :
    (gerbRepRestrictFunctor f φ hq hb).obj V = V.restrict f φ hq hb := (rfl)

/-- Restriction applies the original linear map to each vector. -/
@[simp] theorem gerbRepRestrictFunctor_map_hom_hom_apply {V W : GerbRep T τ} (u : V ⟶ W)
    (x : V.toEquivariant) :
    letI := MulSemiringAction.compHom K T.rightHom
    letI := MulSemiringAction.compHom K S.rightHom
    ((gerbRepRestrictFunctor f φ hq hb).map u).hom.hom x = u.hom.hom x := (rfl)

end Representation.IntertwiningMap
