/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Cokernel
public import TauCeti.RepresentationTheory.GaloisGerb.Restriction.Linear

/-!
# Restriction of gerb representations preserves cokernels

The instance `gerbRepRestrictFunctor_preservesCokernel` identifies the restricted
quotient cofork with a cokernel cofork of the restricted map. The two projections
agree on representatives. Each homogeneous class of the second quotient has a
homogeneous representative for the coarsened grading, even when weights merge.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §2.8.
* `Representation.IntertwiningMap.gerbRepRestrictFunctor_preservesKernel`: the proof here is the
  dual of the proof of this instance for kernels.
* `GroupExtension.GerbRep.cokernelIsColimit` and `CategoryTheory.Limits.Cofork.ext`.
-/

public section

open CategoryTheory CategoryTheory.Limits GroupExtension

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

/-- Restriction preserves the cokernel of each morphism of gerb representations. -/
instance gerbRepRestrictFunctor_preservesCokernel {V W : GerbRep.{_, _, _, _, v} T τ}
    (u : V ⟶ W) : PreservesColimit (parallelPair u 0) (gerbRepRestrictFunctor f φ hq hb) := by
  let := MulSemiringAction.compHom K T.rightHom
  let := MulSemiringAction.compHom K S.rightHom
  let R := gerbRepRestrictFunctor.{v} f φ hq hb
  have hπ (w : (R.obj W).toEquivariant) :
      (R.map (GerbRep.cokernelπ u)).hom.hom w = (GerbRep.cokernelπ (R.map u)).hom.hom w := by
    exact (gerbRepRestrictFunctor_map_hom_hom_apply f φ hq hb (GerbRep.cokernelπ u) w).trans
      ((GerbRep.cokernelπ_apply u w).trans (GerbRep.cokernelπ_apply (R.map u) w).symm)
  apply preservesColimit_of_preserves_colimit_cocone (GerbRep.cokernelIsColimit u)
  refine (isColimitMapCoconeCoforkEquiv' R (GerbRep.comp_cokernelπ u)).symm ?_
  -- Both quotients use the range of the same linear map and the action through φ.
  refine IsColimit.ofIsoColimit (GerbRep.cokernelIsColimit (R.map u)) (Cofork.ext
    (GerbRep.gradedIsoOfSymm (A := R.obj (GerbRep.cokernel u)) (B := GerbRep.cokernel (R.map u))
      (LinearEquiv.refl K _) (fun _ _ ↦ rfl) ?_).symm ?_)
  · apply LinearMap.isHomogeneous_def.mpr
    intro i y hy
    rw [add_zero]
    obtain ⟨w, hw, rfl⟩ := (GerbRep.mem_cokernel_piece_iff (R.map u) i y).mp hy
    have hw' : (R.map (GerbRep.cokernelπ u)).hom.hom w ∈
        (R.obj (GerbRep.cokernel u)).grading.piece i :=
      (R.map (GerbRep.cokernelπ u)).mapsTo i hw
    rw [hπ] at hw'
    exact hw'
  · simp only [CokernelCofork.π_ofπ, Iso.symm_hom]
    apply GerbRep.hom_ext
    rw [GerbRep.comp_hom]
    apply TauCeti.EquivariantModuleCat.hom_ext
    rw [TauCeti.EquivariantModuleCat.comp_hom]
    -- Matching the public projection lemma needs both quotient carriers to reduce
    -- to the same type. Ordinary rewriting keeps the restriction opaque.
    erw [GerbRep.gradedIsoOfSymm_inv_hom_hom]
    exact LinearMap.ext (fun w ↦ (hπ w).symm)

end Representation.IntertwiningMap
