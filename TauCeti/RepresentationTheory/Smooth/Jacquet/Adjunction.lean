/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-!
# First adjointness: the Jacquet functor is left adjoint to parabolic induction

Let `P` be a topological group with a Levi decomposition `P = M ⋉ N`, given by a continuous
homomorphism `φ : P →ₜ* M` with kernel `N` and a continuous section `ι : M →ₜ* P` of `φ`. The
Jacquet functor `V ↦ V_N`, with `M` acting through `ι`, is left adjoint to inflation along `φ`:

`Hom_M(V_N, W) ≅ Hom_P(V, W)`.

If `P` is a subgroup of `G`, composing with Frobenius reciprocity for smooth induction from `P` to
`G` gives **first adjointness**, also called Frobenius reciprocity for parabolic induction:

`Hom_M(V_N, W) ≅ Hom_G(V, Ind_P^G W)`, by `f ↦ (v ↦ (g ↦ f [g v]))`,

for smooth representations `V` of `G` and `W` of `M`. Both functors are unnormalised, and the
adjunction holds over every commutative ring of coefficients.

## Main definitions

* `TauCeti.SmoothRep.jacquetResAdjunction`: the adjunction between the Jacquet functor and
  inflation.
* `TauCeti.SmoothRep.jacquetParabolicIndAdjunction`: first adjointness for the unnormalised
  functors.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 3.2.4.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe u v v' w

section Inflation

variable (A : Type u) [CommRing A] {P : Type v} [Group P] [TopologicalSpace P]
  [SeparatelyContinuousMul P] {M : Type v'} [Group M] [TopologicalSpace M] {N : Subgroup P}
  [N.Normal]

/-- The isomorphism `M ≃ P ⧸ N` given by the section `ι` of `φ`. -/
private def leviEquiv (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
    (hN : N = (φ : P →* M).ker) : M ≃ₜ* P ⧸ N :=
  (ContinuousMulEquiv.quotientKerEquivOfRightInverse φ ι ι.continuous hι hN).symm

/-- The Jacquet functor is the functor of `N`-coinvariants followed by restriction along
`M ≃ P ⧸ N`. -/
private noncomputable def coinvariantsResIso (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
    (hN : N = (φ : P →* M).ker) :
    quotientToCoinvariantsFunctor.{w} A N ⋙ (resEquiv A (leviEquiv φ ι hι hN)).functor ≅
      jacquetFunctor A N ι :=
  Functor.isoWhiskerLeft _ (resFunctorCongr A (ContinuousMonoidHom.ext fun m ↦
    ContinuousMulEquiv.quotientKerEquivOfRightInverse_symm_apply φ ι ι.continuous hι hN m))

/-- Restriction from `M` to `P ⧸ N` and then to `P` is inflation along `φ`. -/
private noncomputable def resQuotientIso (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
    (hN : N = (φ : P →* M).ker) :
    (resEquiv.{w} A (leviEquiv φ ι hι hN)).inverse ⋙ resFunctor A (QuotientTopGroup.mk N) ≅
      resFunctor A φ :=
  resFunctorCompIso A _ (QuotientTopGroup.mk N) ≪≫ resFunctorCongr A (ContinuousMonoidHom.ext
    fun p ↦ ContinuousMulEquiv.quotientKerEquivOfRightInverse_apply_mk φ ι ι.continuous hι hN p)

/-- **The Jacquet functor is left adjoint to inflation.** Let `φ : P →ₜ* M` have kernel `N` and a
continuous section `ι : M →ₜ* P`. Morphisms `V_N ⟶ W` of smooth representations of `M`
correspond to morphisms from `V` to the inflation of `W` along `φ`, by composition with the
projection `V → V_N`. This is the adjunction between `N`-coinvariants and restriction along
`P → P ⧸ N`, transported along the isomorphism `M ≃ P ⧸ N` given by `ι`. -/
noncomputable def jacquetResAdjunction (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
    (hN : N = (φ : P →* M).ker) :
    jacquetFunctor.{w} A N ι ⊣ resFunctor A φ :=
  (((quotientToCoinvariantsAdjunction A N).comp
    (resEquiv A (leviEquiv φ ι hι hN)).toAdjunction).ofNatIsoLeft
      (coinvariantsResIso A φ ι hι hN)).ofNatIsoRight (resQuotientIso A φ ι hι hN)

variable {A} (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker)

/-- The adjunction between the Jacquet functor and inflation sends `f : V_N ⟶ W` to
`v ↦ f [v]`. -/
theorem jacquetResAdjunction_homEquiv_apply_hom_hom_apply {V : SmoothRep.{w} A P}
    {W : SmoothRep.{w} A M} (f : (jacquetFunctor A N ι).obj V ⟶ W) (v : V.obj) :
    ((jacquetResAdjunction A φ ι hι hN).homEquiv V W f).hom.hom v =
      f.hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) := by
  let a₁ := quotientToCoinvariantsAdjunction.{w} A N
  let a₂ := (resEquiv.{w} A (leviEquiv φ ι hι hN)).toAdjunction
  let j := coinvariantsResIso.{u, v, v', w} A φ ι hι hN
  let i := resQuotientIso.{u, v, v', w} A φ ι hι hN
  let f' := a₂.homEquiv ((quotientToCoinvariantsFunctor A N).obj V) W (j.hom.app V ≫ f)
  -- The bijection on morphisms is composition with `j`, then that of `a₂`, then that of `a₁`, then
  -- composition with `i`.
  have h₁ : (jacquetResAdjunction A φ ι hι hN).homEquiv V W f = a₁.homEquiv V _ f' ≫ i.hom.app W :=
    (Adjunction.homEquiv_ofNatIsoRight_apply ((a₁.comp a₂).ofNatIsoLeft j) i f).trans <|
      congrArg (· ≫ i.hom.app W) <|
        (Adjunction.homEquiv_ofNatIsoLeft_apply (a₁.comp a₂) j f).trans
          (congrArg (fun k ↦ k V W (j.hom.app V ≫ f)) (Adjunction.comp_homEquiv a₁ a₂))
  have h₂ : (a₁.homEquiv V _ f').hom.hom v =
      f'.hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) :=
    (congrArg (fun k ↦ k.hom.hom v) (quotientToCoinvariantsAdjunction_homEquiv_apply f')).trans
      (congrArg f'.hom.hom (quotientToCoinvariantsMkQ_hom_hom_apply A N V v))
  -- The unit of `a₂` and the isomorphisms `i` and `j` are identities on the underlying modules.
  have h₃ (x) : f'.hom.hom x = f.hom.hom x :=
    (congrArg (fun k ↦ k.hom.hom x) (a₂.homEquiv_unit (f := j.hom.app V ≫ f))).trans
      (congrArg f.hom.hom (resFunctorCongr_hom_app_hom_hom_apply A _ _ x))
  have h₄ (x) : (i.hom.app W).hom.hom x = x := resFunctorCongr_hom_app_hom_hom_apply A _ W x
  exact (congrArg (fun k ↦ k.hom.hom v) h₁).trans ((h₄ _).trans (h₂.trans (h₃ _)))

/-- The adjunction between the Jacquet functor and inflation sends a morphism `g` from `V` to the
inflation of `W` to `[v] ↦ g v`. -/
theorem jacquetResAdjunction_homEquiv_symm_apply_hom_hom_apply_mk {V : SmoothRep.{w} A P}
    {W : SmoothRep.{w} A M} (g : V ⟶ (resFunctor A φ).obj W) (v : V.obj) :
    (((jacquetResAdjunction A φ ι hι hN).homEquiv V W).symm g).hom.hom
        (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) = g.hom.hom v := by
  obtain ⟨f, rfl⟩ := ((jacquetResAdjunction A φ ι hι hN).homEquiv V W).surjective g
  rw [Equiv.symm_apply_apply, jacquetResAdjunction_homEquiv_apply_hom_hom_apply]

end Inflation

section ParabolicInduction

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {P : Subgroup G} {M : Type v'} [Group M] [TopologicalSpace M]
  {N : Subgroup P} [N.Normal]

/-- **First adjointness**, for the unnormalised functors: the Jacquet functor `V ↦ V_N` on smooth
representations of `G` is left adjoint to parabolic induction from `M`. Here `φ : P →ₜ* M` has
kernel `N` and a continuous section `ι : M →ₜ* P`. -/
noncomputable def jacquetParabolicIndAdjunction (φ : P →ₜ* M) (ι : M →ₜ* P)
    (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker) :
    resFunctor.{max v w} A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙ jacquetFunctor A N ι ⊣
      parabolicInd.{u, v, v', w} A P φ :=
  (resIndAdjunction A P).comp (jacquetResAdjunction A φ ι hι hN)

variable {A} (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker)

/-- First adjointness sends `f : V_N ⟶ W` to `v ↦ (g ↦ f [g v])`. -/
theorem jacquetParabolicIndAdjunction_homEquiv_apply_hom_hom_apply_val_val
    {V : SmoothRep.{max v w} A G} {W : SmoothRep.{max v w} A M}
    (f : (jacquetFunctor A N ι).obj ((resFunctor A
      (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V) ⟶ W) (v : V.obj) (g : G) :
    (((jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN).homEquiv V W f).hom.hom
      v).val.val g =
        f.hom.hom (Coinvariants.mk (((resFunctor A
          (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V).obj.ρ.comp N.subtype)
            (V.obj.ρ g v)) := by
  have h₁ : (jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN).homEquiv V W f =
      resIndHomEquiv V _ ((jacquetResAdjunction A φ ι hι hN).homEquiv _ W f).hom := by
    rw [← resIndAdjunction_homEquiv_apply, jacquetParabolicIndAdjunction, Adjunction.comp_homEquiv]
    exact Equiv.trans_apply _ _ f
  rw [h₁]
  exact (resIndHomEquiv_apply_hom_hom_apply_val_val _ v g).trans
    (jacquetResAdjunction_homEquiv_apply_hom_hom_apply φ ι hι hN f (V.obj.ρ g v))

/-- The inverse of first adjointness sends `F : V ⟶ Ind_P^G W` to `[v] ↦ F(v)(1)`. -/
theorem jacquetParabolicIndAdjunction_homEquiv_symm_apply_hom_hom_apply_mk
    {V : SmoothRep.{max v w} A G} {W : SmoothRep.{max v w} A M}
    (F : V ⟶ (parabolicInd.{u, v, v', w} A P φ).obj W) (v : V.obj) :
    (((jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN).homEquiv V W).symm F).hom.hom
        (Coinvariants.mk (((resFunctor A
          (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V).obj.ρ.comp N.subtype) v) =
      (F.hom.hom v).val.val 1 := by
  obtain ⟨f, rfl⟩ :=
    ((jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN).homEquiv V W).surjective F
  rw [Equiv.symm_apply_apply,
    jacquetParabolicIndAdjunction_homEquiv_apply_hom_hom_apply_val_val, map_one,
    one_apply_eq_self]

end ParabolicInduction

end TauCeti.SmoothRep
