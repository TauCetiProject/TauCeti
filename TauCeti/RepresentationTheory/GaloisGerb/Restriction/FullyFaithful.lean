/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Restriction.Functor
import TauCeti.GroupTheory.GroupExtension.KernelMap.Range
import TauCeti.RepresentationTheory.GaloisGerb.Grading

/-!
# Fullness and faithfulness of restriction of gerb representations

Restriction along a homomorphism `φ` of gerbs over a common Galois group retains the vector space,
so it is faithful. If the map `f` on weights is injective, then a graded map for the coarsened
weights is graded for the original weights, so it commutes with the band. The band and the image
of `φ` generate the target gerb, hence restriction is also full.

## Main results

* `Representation.IntertwiningMap.faithful_gerbRepRestrictFunctor`
* `Representation.IntertwiningMap.full_gerbRepRestrictFunctor`

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §2.8 and §2.10.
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
    (f : Representation.IntertwiningMap τ ρ) (φ : E →* D)
    (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative))

/-- Restriction along a homomorphism of gerbs is faithful. -/
instance faithful_gerbRepRestrictFunctor :
    (gerbRepRestrictFunctor.{v} f φ hq hb).Faithful where
  map_injective {V W u w} h := by
    let := MulSemiringAction.compHom K T.rightHom
    let := MulSemiringAction.compHom K S.rightHom
    refine GerbRep.hom_ext (EquivariantModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    have h' := LinearMap.congr_fun (congrArg (fun t ↦ t.hom.hom) h) x
    exact (gerbRepRestrictFunctor_map_hom_hom_apply f φ hq hb u x).symm.trans
      (h'.trans (gerbRepRestrictFunctor_map_hom_hom_apply f φ hq hb w x))

/-- Restriction along a homomorphism of gerbs is full if the map on weights is injective. -/
theorem full_gerbRepRestrictFunctor (hf : Function.Injective f) :
    (gerbRepRestrictFunctor.{v} f φ hq hb).Full where
  map_surjective {V W} u := by
    let := MulSemiringAction.compHom K T.rightHom
    let := MulSemiringAction.compHom K S.rightHom
    let h : V.toEquivariant →ₗ[K] W.toEquivariant := u.hom.hom
    have hg (y : Y) : Set.MapsTo h (V.grading.piece y) (W.grading.piece y) := by
      have hp (U : GerbRep T τ) :
          (U.restrict f φ hq hb).grading.piece (f y) = U.grading.piece y := by
        rw [GerbRep.restrict_piece, coarsenGrading_apply_of_injective _ hf]
      intro x hx
      exact (hp W).le (u.mapsTo (f y) ((hp V).ge hx))
    have hc (e : D) (x : V.toEquivariant) : h (e • x) = e • h x := by
      have hsurj : Function.Surjective (T.rightHom.comp φ) := by
        rw [show T.rightHom.comp φ = S.rightHom from MonoidHom.ext hq]
        exact S.rightHom_surjective
      obtain ⟨_, ⟨d, rfl⟩, _, ⟨a, rfl⟩, rfl⟩ :=
        (T.range_inl_mul_range_eq_univ φ hsurj).symm ▸ Set.mem_univ e
      rw [mul_smul, mul_smul, GerbRep.map_inl_smul_of_mapsTo V W h hg d]
      exact congrArg (T.inl d • ·)
        ((congrArg u.hom.hom (GerbRep.restrict_smul V f φ hq hb a x).symm).trans
          ((u.hom.comm a x).trans (GerbRep.restrict_smul W f φ hq hb a (u.hom.hom x))))
    refine ⟨⟨⟨h, hc⟩, hg⟩,
      GerbRep.hom_ext (EquivariantModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))⟩
    exact gerbRepRestrictFunctor_map_hom_hom_apply f φ hq hb _ x

end Representation.IntertwiningMap

end
