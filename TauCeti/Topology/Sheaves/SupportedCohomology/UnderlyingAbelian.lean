/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.UnderlyingAbelian
public import TauCeti.Topology.Sheaves.Flasque.Module
import TauCeti.Algebra.Homology.Ext.Map.Precomp

/-!
# Cohomology with supports of a sheaf of modules and of its underlying abelian sheaf

Let `R` be a commutative ring and `F` a sheaf of `R`-modules on a topological space `X`. Its
cohomology with supports in a closed subset `S` can be computed in sheaves of `R`-modules, as
`H_Sⁿ(W, F) = Extⁿ(Q_S(W), F)` (`CategoryTheory.Sheaf.supportedModuleH`), or in abelian sheaves,
as the cohomology with supports of the underlying abelian sheaf of `F`
(`CategoryTheory.Sheaf.supportedH`). This file proves that the two agree.

More generally, for an inclusion of opens `i : U ⟶ V` the comparison
`Extⁿ(R_{V,U}, F) ⟶ Hⁿ(V, U; F)` of `TauCeti.CategoryTheory.relativeExtToForget` is bijective in
every degree (`TauCeti.CategoryTheory.relativeExtToForget_bijective`). In degree zero both sides
are the sections over `V` restricting to zero on `U`. The underlying abelian sheaf of an injective
sheaf of `R`-modules is flasque, so it has no higher relative cohomology, and the comparison is
bijective in higher degrees by dimension shifting
(`CategoryTheory.Functor.mapExtPrecomp_bijective`).

For cohomology with supports this gives an additive equivalence from `H_Sⁿ(W, F)` computed with
module coefficients to `H_Sⁿ(W, F)` computed with the underlying abelian sheaf
(`CategoryTheory.Sheaf.supportedModuleHForgetAddEquiv`). It is the identity on supported sections
in degree zero, and it is compatible with restriction to smaller opens, with morphisms of
coefficient sheaves and with the connecting maps of short exact sequences of coefficients. As
presheaves, `W ↦ H_Sⁿ(W, F)` computed with module coefficients has underlying presheaf of abelian
groups `W ↦ H_Sⁿ(W, F)` computed with abelian coefficients
(`CategoryTheory.Sheaf.supportedModuleHPresheafForgetIso`). This is how statements about the
abelian theory transfer to sheaves of modules, for instance the vanishing criterion
`CategoryTheory.Sheaf.isZero_supportedHSheaf_iff_isZero_supportedModuleHSheaf` for `𝓗_Sⁿ(F)`.

## Main declarations

* `TauCeti.CategoryTheory.relativeExtToForget_bijective`: the relative comparison is bijective;
* `CategoryTheory.Sheaf.supportedModuleHForgetAddEquiv`: `H_Sⁿ(W, F)` computed with module
  coefficients is additively equivalent to `H_Sⁿ(W, F)` computed with the underlying abelian sheaf;
* `CategoryTheory.Sheaf.supportedModuleHForgetAddEquiv_supportedModuleHPresheaf_map`,
  `CategoryTheory.Sheaf.supportedModuleHForgetAddEquiv_comp`: compatibility with restriction and
  with `Ext` classes between coefficient sheaves;
* `CategoryTheory.Sheaf.supportedModuleHPresheafForgetIso`: the isomorphism of presheaves of
  abelian groups.
* `CategoryTheory.Sheaf.supportedModuleHPresheafForgetIso_hom_map`: compatibility of the
  comparison with enlargement of support.
* `CategoryTheory.Sheaf.toH'_supportedModuleHForgetAddEquiv_supportedModuleHPresheafMap_app`:
  compatibility with forgetting support to ordinary cohomology.

## References

* A. Grothendieck, *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. 9 (1957), §3.
* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
* M. Kashiwara and P. Schapira, *Sheaves on Manifolds*, §2.6.
* Formal Conjectures authors, [FundamentalClass.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Definitions/AlgebraicGeometry/Cycle/FundamentalClass.lean),
  for enlargement and forgetting of support for the Betti cycle class.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Abelian

universe u

namespace TauCeti.CategoryTheory

variable {X : TopCat.{u}} (R : Type u) [CommRing R]

/-- For an inclusion of opens `i : U ⟶ V`, the comparison `Extⁿ(R_{V,U}, F) ⟶ Hⁿ(V, U; F)`
between the relative cohomology of a sheaf of `R`-modules and that of its underlying abelian sheaf
is bijective in every degree. -/
theorem relativeExtToForget_bijective {U V : Opens X} (i : U ⟶ V)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) (n : ℕ) :
    Function.Bijective (relativeExtToForget.{u, u} _ R i F n) := by
  rw [relativeExtToForget_eq_mapExtPrecomp]
  refine Functor.mapExtPrecomp_bijective _ _ (fun G ↦ ?_) (fun I _ n ↦ ?_) F n
  · -- in degree zero the comparison is bijective, and `Ext⁰` is the group of morphisms
    refine (Function.Bijective.of_comp_iff' (Ext.mk₀_bijective.{u} _ _) _).1 ?_
    convert (relativeExtToForget_zero_bijective.{u, u} _ R i G).comp (Ext.mk₀_bijective _ _)
      using 1
    ext1 f
    simp only [Function.comp_apply, relativeExtToForget_eq_mapExtPrecomp,
      Functor.mapExtPrecomp_mk₀]
  · -- the underlying abelian sheaf of `I` is flasque
    have : TopCat.Presheaf.IsFlasque ((sheafCompose (Opens.grothendieckTopology X)
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj I).obj := by
      rw [sheafCompose_obj_obj]
      infer_instance
    infer_instance

end TauCeti.CategoryTheory

namespace CategoryTheory.Sheaf

open TauCeti.CategoryTheory

variable {X : TopCat.{u}}

variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))

noncomputable section

/-- Cohomology with supports in `S` of a sheaf of `R`-modules `F`, computed with module
coefficients, is additively equivalent to the cohomology with supports in `S` of the underlying
abelian sheaf of `F`. -/
def supportedModuleHForgetAddEquiv (S : Closeds X) (W : Opens X) (n : ℕ) :
    F.supportedModuleH S W n ≃+
      ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedH S W n :=
  AddEquiv.ofBijective (relativeExtToForget _ R (S.complInclusion W) F n)
    (relativeExtToForget_bijective R (S.complInclusion W) F n)

lemma supportedModuleHForgetAddEquiv_apply (S : Closeds X) (W : Opens X) {n : ℕ}
    (x : F.supportedModuleH S W n) :
    F.supportedModuleHForgetAddEquiv S W n x = relativeExtToForget _ R (S.complInclusion W) F n x :=
  (rfl)

/-- In degree zero, the equivalence `supportedModuleHForgetAddEquiv` is the identity on the sections
of `F` supported in `S`. -/
lemma coe_supportedHZeroEquiv_supportedModuleHForgetAddEquiv (S : Closeds X) (W : Opens X)
    (x : F.supportedModuleH S W 0) :
    ((((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHZeroEquiv S
        W (F.supportedModuleHForgetAddEquiv S W 0 x)).val : F.obj.obj (op W)) =
      (F.supportedModuleHZeroEquiv S W x).val := by
  rw [coe_supportedHZeroEquiv_apply, coe_supportedModuleHZeroEquiv_apply]
  exact coe_relativeExtZeroEquiv_relativeExtToForget _ R (S.complInclusion W) F x

/-- The equivalence `supportedModuleHForgetAddEquiv` commutes with restriction to smaller opens. -/
lemma supportedModuleHForgetAddEquiv_supportedModuleHPresheaf_map (S : Closeds X) {n : ℕ}
    {W W' : (Opens X)ᵒᵖ} (h : W ⟶ W') (x : F.supportedModuleH S W.unop n) :
    F.supportedModuleHForgetAddEquiv S W'.unop n ((F.supportedModuleHPresheaf S n).map h x) =
      ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHRestrict S
        (leOfHom h.unop) n (F.supportedModuleHForgetAddEquiv S W.unop n x) := by
  rw [supportedHRestrict_apply, TauCeti.RelativeExt.map_apply]
  exact relativeExtToForget_mk₀_relativeCokernelMap_comp _ R
    (S.complInclusion W'.unop) (S.complInclusion W.unop) _ h.unop rfl F x

/-- The equivalence `supportedModuleHForgetAddEquiv` is natural in the coefficients: it carries the
Yoneda product with an `Ext` class between sheaves of `R`-modules, such as a morphism of sheaves or
the connecting class of a short exact sequence, to the Yoneda product with the underlying `Ext`
class of abelian sheaves. -/
lemma supportedModuleHForgetAddEquiv_comp
    {G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} (S : Closeds X) (W : Opens X)
    {m n k : ℕ} (x : F.supportedModuleH S W m) (α : Ext F G n) (h : m + n = k) :
    G.supportedModuleHForgetAddEquiv S W k (x.comp α h) =
      (F.supportedModuleHForgetAddEquiv S W m x).comp
        (α.mapExactFunctor (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))) h :=
  relativeExtToForget_comp _ R _ x α h

/-- The comparison with abelian coefficients commutes with enlargement of the support. -/
lemma supportedModuleHForgetAddEquiv_supportedModuleHPresheafMap_app
    {Z S : Closeds X} (hZS : Z ≤ S) (W : Opens X) {n : ℕ}
    (x : F.supportedModuleH Z W n) :
    F.supportedModuleHForgetAddEquiv S W n ((F.supportedModuleHPresheafMap hZS n).app (op W) x) =
      ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHMap hZS W n
        (F.supportedModuleHForgetAddEquiv Z W n x) := by
  simp only [supportedModuleHForgetAddEquiv_apply, supportedModuleHPresheafMap_app_apply,
    Closeds.supportedFreeModuleSheafFunctorMap_app, supportedHMap_apply,
    TauCeti.RelativeExt.map_apply]
  exact relativeExtToForget_mk₀_relativeCokernelMap_comp _ R (S.complInclusion W)
    (Z.complInclusion W) _ (𝟙 W) rfl F x

/-- After comparison with abelian coefficients, enlarging the support and then forgetting it
has the same effect as forgetting the original support. -/
lemma toH'_supportedModuleHForgetAddEquiv_supportedModuleHPresheafMap_app
    {Z S : Closeds X} (hZS : Z ≤ S) (W : Opens X) {n : ℕ}
    (x : F.supportedModuleH Z W n) :
    relativeH'.toH'
        ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F)
        (S.complInclusion W) n
        (F.supportedModuleHForgetAddEquiv S W n
          ((F.supportedModuleHPresheafMap hZS n).app (op W) x)) =
      relativeH'.toH'
        ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F)
        (Z.complInclusion W) n (F.supportedModuleHForgetAddEquiv Z W n x) := by
  rw [supportedModuleHForgetAddEquiv_supportedModuleHPresheafMap_app, toH'_supportedHMap]

/-- The presheaf `W ↦ H_Sⁿ(W, F)` of a sheaf of `R`-modules, viewed as a presheaf of abelian
groups, is isomorphic to the presheaf `W ↦ H_Sⁿ(W, F)` of its underlying abelian sheaf. -/
def supportedModuleHPresheafForgetIso (S : Closeds X) (n : ℕ) :
    F.supportedModuleHPresheaf S n ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅
      ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHPresheaf
        S n :=
  NatIso.ofComponents (fun W ↦ (F.supportedModuleHForgetAddEquiv S W.unop n).toAddCommGrpIso)
    fun {W W'} h ↦ by
      ext x
      exact F.supportedModuleHForgetAddEquiv_supportedModuleHPresheaf_map S h x

@[simp↓]
lemma supportedModuleHPresheafForgetIso_hom_app_apply (S : Closeds X) (n : ℕ) (W : (Opens X)ᵒᵖ)
    (x : F.supportedModuleH S W.unop n) :
    (F.supportedModuleHPresheafForgetIso S n).hom.app W x =
      F.supportedModuleHForgetAddEquiv S W.unop n x :=
  (rfl)

@[simp↓]
lemma supportedModuleHPresheafForgetIso_inv_app_apply (S : Closeds X) (n : ℕ) (W : (Opens X)ᵒᵖ)
    (x : ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedH S
      W.unop n) :
    (F.supportedModuleHPresheafForgetIso S n).inv.app W x =
      (F.supportedModuleHForgetAddEquiv S W.unop n).symm x :=
  (rfl)

/-- The presheaf isomorphism with abelian coefficients commutes with enlargement of support. -/
@[reassoc]
lemma supportedModuleHPresheafForgetIso_hom_map {Z S : Closeds X} (hZS : Z ≤ S) (n : ℕ) :
    Functor.whiskerRight (F.supportedModuleHPresheafMap hZS n)
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) ≫
        (F.supportedModuleHPresheafForgetIso S n).hom =
      (F.supportedModuleHPresheafForgetIso Z n).hom ≫
        ((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHPresheafMap
          hZS n := by
  ext W x
  -- Evaluating composition and whiskering leaves bundled module and abelian-group carriers.
  -- Expose both underlying maps together before applying the elementwise comparison.
  change (F.supportedModuleHPresheafForgetIso S n).hom.app W
      ((F.supportedModuleHPresheafMap hZS n).app W x) =
    (((sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F).supportedHPresheafMap
      hZS n).app W ((F.supportedModuleHPresheafForgetIso Z n).hom.app W x)
  -- The component lemmas use Ext carriers, so rewriting needs reducibility of the bundles.
  erw [supportedModuleHPresheafForgetIso_hom_app_apply, supportedHPresheafMap_app_apply,
    supportedModuleHPresheafForgetIso_hom_app_apply]
  exact F.supportedModuleHForgetAddEquiv_supportedModuleHPresheafMap_app hZS W.unop x

/-- The comparison with abelian coefficients commutes with Yoneda postcomposition.
This includes coefficient morphisms and the connecting classes of short exact sequences. -/
@[reassoc]
lemma supportedModuleHPresheafForgetIso_hom_postcomp
    {G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} (S : Closeds X)
    {m n k : ℕ} (α : Ext F G n) (h : m + n = k) :
    Functor.whiskerRight (supportedModuleHPresheafPostcomp S α h)
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) ≫
        (G.supportedModuleHPresheafForgetIso S k).hom =
      (F.supportedModuleHPresheafForgetIso S m).hom ≫
        supportedHPresheafPostcomp S
          (α.mapExactFunctor (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))) h := by
  ext W x
  -- Unbundle composition and whiskering: forgetting scalars leaves the same section maps.
  change (G.supportedModuleHPresheafForgetIso S k).hom.app W
      ((supportedModuleHPresheafPostcomp S α h).app W x) =
    (supportedHPresheafPostcomp S
      (α.mapExactFunctor (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))) h).app W
      ((F.supportedModuleHPresheafForgetIso S m).hom.app W x)
  -- The evaluated functor objects are bundled modules, whereas the computation lemmas
  -- use Ext carriers; `erw` crosses these definitionally equal carrier wrappers.
  erw [supportedModuleHPresheafForgetIso_hom_app_apply,
    supportedModuleHPresheafPostcomp_app_apply, supportedHPresheafPostcomp_app_apply,
    supportedModuleHPresheafForgetIso_hom_app_apply]
  exact F.supportedModuleHForgetAddEquiv_comp S W.unop x α h

end

end CategoryTheory.Sheaf
