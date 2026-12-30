/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Restriction.Functor
import TauCeti.RepresentationTheory.GaloisGerb.Grading

/-!
# Restriction along conjugate gerb morphisms

For two homomorphisms over the same quotient inducing the dual of the same map on weights,
`Representation.IntertwiningMap.gerbRepRestrictFunctorIso` compares the restriction functors
when a band element conjugates the first homomorphism to the second. Its components and
their inverses act by that element and its inverse, respectively.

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
    (f : Representation.IntertwiningMap τ ρ) (φ ψ : E →* D)
    (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative))
    (hq' : ∀ a, T.rightHom (ψ a) = S.rightHom a)
    (hb' : ∀ d, ψ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative))

private noncomputable def restrictConjMap
    (b : Multiplicative Y →* Kˣ)
    (h : ∀ a, T.inl b * φ a = ψ a * T.inl b)
    (V : GerbRep T τ) :
    (gerbRepRestrictFunctor f φ hq hb).obj V ⟶ (gerbRepRestrictFunctor f ψ hq' hb').obj V := by
  -- The object formula is definitional. Keep the restricted carriers for the grading proof.
  change V.restrict f φ hq hb ⟶ V.restrict f ψ hq' hb'
  letI := MulSemiringAction.compHom K T.rightHom
  letI := MulSemiringAction.compHom K S.rightHom
  refine ⟨EquivariantModuleCat.homMk (GerbModule.inlEnd V.toEquivariant b) ?_, ?_⟩
  · intro a x
    rw [GerbRep.restrict_smul, GerbRep.restrict_smul]
    -- The restricted carriers are definitionally the original vector space.
    suffices ∀ y : V.toEquivariant, GerbModule.inlEnd V.toEquivariant b (φ a • y) =
        ψ a • GerbModule.inlEnd V.toEquivariant b y from this x
    intro y
    rw [GerbModule.inlEnd_apply, GerbModule.inlEnd_apply, ← mul_smul, h, mul_smul]
  · intro i x hx
    have hl : LinearMap.IsHomogeneous (GerbModule.inlEnd V.toEquivariant b)
        V.grading.piece V.grading.piece 0 := by
      apply LinearMap.isHomogeneous_def.mpr
      intro j y hy
      rw [GerbModule.inlEnd_apply]
      simpa only [T.rightHom_inl, map_one, one_apply_eq_self, add_zero] using
        V.smul_mem (T.inl b) j y hy
    rw [GerbRep.restrict_piece] at hx ⊢
    -- MapsTo uses the underlying sets of the coarsened submodules.
    change GerbModule.inlEnd V.toEquivariant b x ∈ coarsenGrading V.grading.piece f i
    simpa only [add_zero] using (hl.coarsenGrading_zero f).map_mem (p := i) hx

/-- Evaluate the component for a band element intertwining the two morphisms. -/
private theorem restrictConjMap_hom_hom_apply
    (b : Multiplicative Y →* Kˣ) (h : ∀ a, T.inl b * φ a = ψ a * T.inl b)
    (V : GerbRep T τ) (x : V.toEquivariant) :
    letI := MulSemiringAction.compHom K T.rightHom
    letI := MulSemiringAction.compHom K S.rightHom
    (restrictConjMap f φ ψ hq hb hq' hb' b h V).hom.hom x = T.inl b • x := by
  -- The homMk projection is the original endomorphism on the restricted carrier.
  change GerbModule.inlEnd V.toEquivariant b x = T.inl b • x
  rw [GerbModule.inlEnd_apply]

/-- If the two morphisms over the quotient induce the dual of `f` on bands and
`b` conjugates `φ` to `ψ`, its action identifies the two restriction functors. -/
noncomputable def gerbRepRestrictFunctorIso
    (b : Multiplicative Y →* Kˣ)
    (h : ∀ a, T.inl b * φ a = ψ a * T.inl b) :
    gerbRepRestrictFunctor.{v} f φ hq hb ≅ gerbRepRestrictFunctor f ψ hq' hb' := by
  letI := MulSemiringAction.compHom K T.rightHom
  letI := MulSemiringAction.compHom K S.rightHom
  have hi : ∀ a, T.inl (b⁻¹) * ψ a = φ a * T.inl (b⁻¹) := fun a ↦ by
    rw [map_inv T.inl b]
    have ha : SemiconjBy (T.inl b) (φ a) (ψ a) := h a
    exact (SemiconjBy.inv_symm_left ha).eq
  refine NatIso.ofComponents (fun V ↦
    { hom := restrictConjMap f φ ψ hq hb hq' hb' b h V
      inv := restrictConjMap f ψ φ hq' hb' hq hb b⁻¹ hi V
      hom_inv_id := ?_
      inv_hom_id := ?_ }) (fun {V W} u ↦ ?_)
  all_goals
    apply GerbRep.hom_ext
    simp only [GerbRep.comp_hom, GerbRep.id_hom]
    apply EquivariantModuleCat.hom_ext
    simp only [EquivariantModuleCat.comp_hom, EquivariantModuleCat.id_hom]
    ext x
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
  -- Evaluation changes the restricted carriers back to the original vector spaces.
  · erw [restrictConjMap_hom_hom_apply, restrictConjMap_hom_hom_apply]
    suffices ∀ y : V.toEquivariant, T.inl (b⁻¹) • T.inl b • y = y from this x
    intro y
    rw [map_inv T.inl b, inv_smul_smul]
  -- The inverse comparison exchanges the two restricted carriers.
  · erw [restrictConjMap_hom_hom_apply, restrictConjMap_hom_hom_apply]
    suffices ∀ y : V.toEquivariant, T.inl b • T.inl (b⁻¹) • y = y from this x
    intro y
    rw [map_inv T.inl b, smul_inv_smul]
  -- Each restricted morphism acts on the carrier of its original representation.
  · erw [gerbRepRestrictFunctor_map_hom_hom_apply f φ hq hb u,
      restrictConjMap_hom_hom_apply f φ ψ hq hb hq' hb' b h W,
      restrictConjMap_hom_hom_apply f φ ψ hq hb hq' hb' b h V,
      gerbRepRestrictFunctor_map_hom_hom_apply f ψ hq' hb' u]
    exact (u.hom.comm (T.inl b) x).symm

variable
    (b : Multiplicative Y →* Kˣ)
    (h : ∀ a, T.inl b * φ a = ψ a * T.inl b)

/-- The forward component acts by the conjugating band element. -/
@[simp] theorem gerbRepRestrictFunctorIso_hom_app_hom_hom_apply
    (V : GerbRep T τ) (x : V.toEquivariant) :
    letI := MulSemiringAction.compHom K T.rightHom
    letI := MulSemiringAction.compHom K S.rightHom
    ((gerbRepRestrictFunctorIso f φ ψ hq hb hq' hb' b h).hom.app V).hom.hom x =
      T.inl b • x :=
  restrictConjMap_hom_hom_apply f φ ψ hq hb hq' hb' b h V x

/-- The inverse component acts by the inverse of the conjugating band element. -/
@[simp] theorem gerbRepRestrictFunctorIso_inv_app_hom_hom_apply
    (V : GerbRep T τ) (x : V.toEquivariant) :
    letI := MulSemiringAction.compHom K T.rightHom
    letI := MulSemiringAction.compHom K S.rightHom
    ((gerbRepRestrictFunctorIso f φ ψ hq hb hq' hb' b h).inv.app V).hom.hom x =
      T.inl (b⁻¹) • x := by
  simp only [gerbRepRestrictFunctorIso, NatIso.ofComponents_inv_app]
  apply restrictConjMap_hom_hom_apply

end Representation.IntertwiningMap
