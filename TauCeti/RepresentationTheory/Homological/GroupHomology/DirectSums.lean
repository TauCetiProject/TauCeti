/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.Algebra.Category.ModuleCat.Finsupp
public import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Group homology commutes with direct sums

The inhomogeneous chains of a colimit of representations are the colimit of the chains, because
they are finitely supported functions on powers of the group. Homology of complexes of modules
commutes with colimits of every exact shape. So `Hₙ(G, -)` preserves colimits of every shape whose
colimits of modules are exact. Direct sums of modules are exact, which gives
`⨁ᵢ Hₙ(G, Aᵢ) ≃ Hₙ(G, ⨁ᵢ Aᵢ)` for a family of representations of any size, in every degree.

## Main results

* `TauCeti.groupHomology.chainsFunctor_preservesColimits`: inhomogeneous chains preserve colimits of
  representations.
* `TauCeti.groupHomology.functor_preservesColimitsOfShape`: `Hₙ(G, -)` preserves colimits of every
  exact shape.
* `CategoryTheory.Limits.IsColimit.groupHomologyDirectSumEquiv`: the homology of a direct sum of
  representations is the direct sum of the homologies, by the maps that the inclusions induce.

## References

* K. S. Brown, *Cohomology of Groups*, Springer, 1982, Chapter III.
-/

public section

noncomputable section

open CategoryTheory Limits DirectSum

universe u

namespace TauCeti.groupHomology

open _root_.groupHomology

variable (k G : Type u) [CommRing k] [Group G]

/-- The degree `n` inhomogeneous chains are the finitely supported functions from `Gⁿ` to the
representation, naturally in the representation. -/
private def chainsFunctorCompEvalIso (n : ℕ) :
    chainsFunctor k G ⋙ HomologicalComplex.eval _ _ n ≅
      forget₂ (Rep k G) (ModuleCat k) ⋙ ModuleCat.finsuppFunctor k (Fin n → G) :=
  -- The degree `n` chains of `A` are the module `(Fin n → G) →₀ A` by definition.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    ModuleCat.hom_ext (chainsMap_id_f_hom_eq_mapRange n f)

/-- Inhomogeneous chains preserve colimits of representations. -/
instance chainsFunctor_preservesColimits : PreservesColimits (chainsFunctor k G) where
  preservesColimitsOfShape := HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦
    preservesColimitsOfShape_of_natIso (chainsFunctorCompEvalIso k G n).symm

/-- `Hₙ(G, -)` is the functor of inhomogeneous chains followed by the homology in degree `n`. -/
private def functorIsoChainsFunctorComp (n : ℕ) :
    functor k G n ≅
      chainsFunctor k G ⋙ HomologicalComplex.homologyFunctor (ModuleCat k) _ n :=
  -- `groupHomology A n` is the homology of the chain complex of `A`, and `groupHomology.map` is the
  -- map on homology of the chain map, both by definition.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- `Hₙ(G, -)` preserves colimits of every shape whose colimits of modules are exact. In particular,
it preserves direct sums. -/
instance functor_preservesColimitsOfShape (n : ℕ) (J : Type u) [SmallCategory J]
    [HasExactColimitsOfShape J (ModuleCat.{u} k)] : PreservesColimitsOfShape J (functor k G n) :=
  preservesColimitsOfShape_of_natIso (functorIsoChainsFunctorComp k G n).symm

end TauCeti.groupHomology

namespace CategoryTheory.Limits.IsColimit

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G] {ι : Type u} [DecidableEq ι]
  {A : ι → Rep k G} {P : Rep k G} {s : ∀ i, A i ⟶ P}

/-- **Group homology commutes with direct sums.** If `P` is the direct sum of the representations
`A i` with inclusions `s i`, then `Hₙ(G, P)` is the direct sum of the modules `Hₙ(G, A i)`, by the
maps that the inclusions induce. The index type can be infinite. -/
def groupHomologyDirectSumEquiv (hP : IsColimit (Cofan.mk P s)) (n : ℕ) :
    (⨁ i, groupHomology (A i) n) ≃ₗ[k] groupHomology P n :=
  ((ModuleCat.coproductCoconeIsColimit.{u, u, u} fun i ↦
    groupHomology (A i) n).coconePointUniqueUpToIso
      (isColimitCofanMkObjOfIsColimit (functor k G n) _ s hP)).toLinearEquiv

/-- `CategoryTheory.Limits.IsColimit.groupHomologyDirectSumEquiv` sends a class of the summand `i`
to its image under the map that the inclusion `s i` induces. -/
@[simp]
theorem groupHomologyDirectSumEquiv_lof (hP : IsColimit (Cofan.mk P s)) (n : ℕ) (i : ι)
    (x : groupHomology (A i) n) :
    hP.groupHomologyDirectSumEquiv n (DirectSum.lof k ι (fun i ↦ groupHomology (A i) n) i x) =
      groupHomology.map (MonoidHom.id G) (s i) n x :=
  ConcreteCategory.congr_hom
    ((ModuleCat.coproductCoconeIsColimit.{u, u, u} _).comp_coconePointUniqueUpToIso_hom
      (isColimitCofanMkObjOfIsColimit (functor k G n) _ s hP) ⟨i⟩) x

/-- The inverse of `CategoryTheory.Limits.IsColimit.groupHomologyDirectSumEquiv` sends the image of
a class of `A i` to this class in the summand `i`. -/
@[simp]
theorem groupHomologyDirectSumEquiv_symm_map (hP : IsColimit (Cofan.mk P s)) (n : ℕ) (i : ι)
    (x : groupHomology (A i) n) :
    (hP.groupHomologyDirectSumEquiv n).symm (groupHomology.map (MonoidHom.id G) (s i) n x) =
      DirectSum.lof k ι (fun i ↦ groupHomology (A i) n) i x := by
  rw [LinearEquiv.symm_apply_eq, groupHomologyDirectSumEquiv_lof]

/-- `CategoryTheory.Limits.IsColimit.groupHomologyDirectSumEquiv` is natural: if a morphism `F` of
direct sums restricts to `f i` on the summand `i`, then the map that `F` induces on homology is the
direct sum of the maps that the `f i` induce. -/
theorem groupHomologyDirectSumEquiv_lmap {B : ι → Rep k G} {Q : Rep k G} {t : ∀ i, B i ⟶ Q}
    (hP : IsColimit (Cofan.mk P s)) (hQ : IsColimit (Cofan.mk Q t)) {F : P ⟶ Q}
    {f : ∀ i, A i ⟶ B i} (h : ∀ i, s i ≫ F = f i ≫ t i) (n : ℕ)
    (x : ⨁ i, groupHomology (A i) n) :
    hQ.groupHomologyDirectSumEquiv n
        (DirectSum.lmap (fun i ↦ (groupHomology.map (MonoidHom.id G) (f i) n).hom) x) =
      groupHomology.map (MonoidHom.id G) F n (hP.groupHomologyDirectSumEquiv n x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [← DirectSum.lof_eq_of k, DirectSum.lmap_lof, groupHomologyDirectSumEquiv_lof,
      groupHomologyDirectSumEquiv_lof, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ← map_id_comp, ← map_id_comp, h]
  | add x y hx hy => simp only [map_add, hx, hy]

end CategoryTheory.Limits.IsColimit
