/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Topology.Sheaves.SupportedCohomology
public import TauCeti.Topology.Sets.Closeds
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp

/-!
# Cohomology with closed supports for sheaves of modules

Let `R` be a commutative ring, `F` a sheaf of `R`-modules on a topological space `X`, `W` an open
subset and `S` a closed subset. The sections of `F` over `W` supported in `S` form the
`R`-submodule `Γ_S(W, F)` of `F(W)` of sections whose restriction to `W ∖ S` vanishes.

Write `R_O` for the free sheaf of `R`-modules on an open `O`
(`TauCeti.CategoryTheory.freeModuleYonedaSheafFunctor`) and `Q_S(W)` for the cokernel of
`R_{W ∖ S} ⟶ R_W`. Morphisms `Q_S(W) ⟶ F` are `R`-linearly the supported sections `Γ_S(W, F)`, and
the cohomology of `F` on `W` with supports in `S` is defined as `H_Sⁿ(W, F) = Extⁿ(Q_S(W), F)`, an
`R`-module. This is the `R`-linear counterpart of `CategoryTheory.Sheaf.supportedH`, which treats
sheaves of abelian groups with the free abelian sheaves in place of `R_O`.

For opens `W' ≤ W` the inclusion of pairs `(W', W' ∖ S) ⟶ (W, W ∖ S)` induces a morphism
`Q_S(W') ⟶ Q_S(W)`; this makes `W ↦ Q_S(W)` a functor, and applying `R`-linear `Ext` makes
`W ↦ H_Sⁿ(W, F)` a presheaf of `R`-modules, functorial in `F`. In degree zero it is `Γ_S(W, F)`
with the restriction of sections. On an open disjoint from `S` the cohomology with supports
in `S` vanishes.

*Excision* says that cohomology with supports in `S` only depends on a neighbourhood of `S`: if
`W' ≤ W` and `S ∩ W ⊆ W'`, the map `Q_S(W') ⟶ Q_S(W)` is an isomorphism, because a section over
`W'` supported in `S` glues with zero on `W ∖ S` to a unique section over `W` supported in `S`.
Hence restriction is an `R`-linear isomorphism `H_Sⁿ(W, F) ≃ₗ[R] H_Sⁿ(W', F)`.

For closed subsets `Z ≤ S` the inclusions of pairs `(W, W ∖ S) ⟶ (W, W ∖ Z)` give maps
`Q_S(W) ⟶ Q_Z(W)`, and since `(W ∖ Z) ∖ S = W ∖ S` the sequence
`0 ⟶ Q_S(W ∖ Z) ⟶ Q_S(W) ⟶ Q_Z(W) ⟶ 0` is short exact. Its long exact `Ext` sequence is the long
exact sequence of supports

`⋯ ⟶ H_Zⁿ(W, F) ⟶ H_Sⁿ(W, F) ⟶ H_Sⁿ(W ∖ Z, F) ⟶ H_Zⁿ⁺¹(W, F) ⟶ ⋯`,

whose first map enlarges the support and whose second map is restriction to `W ∖ Z`. Its
connecting maps commute with restriction to smaller opens and with enlarging `Z` inside `S`
(`CategoryTheory.Sheaf.supportedModuleHPresheafMap_app_supportedModuleHδ`). In degree zero,
with `S` the whole space, it begins `0 ⟶ Γ_Z(W, F) ⟶ F(W) ⟶ F(W ∖ Z) ⟶ H_Z¹(W, F) ⟶ H¹(W, F)`,
where `H¹(W, F)` is cohomology with supports in the whole space.

For an `Ext` class `α : Extⁿ(F, G)` between sheaves of `R`-modules, the Yoneda product defines a
morphism `H_Sᵐ(-, F) ⟶ H_Sᵐ⁺ⁿ(-, G)` of supported cohomology presheaves
(`CategoryTheory.Sheaf.supportedModuleHPresheafPostcomp`), compatible with open restriction,
composition of `Ext` classes, and enlarging the closed support, and recovering
`supportedModuleHPresheafFunctor` on `Ext.mk₀ f`. This is the `R`-linear counterpart of
`CategoryTheory.Sheaf.supportedHPresheafPostcomp` and
`CategoryTheory.Sheaf.isIso_supportedHPresheafPostcomp` in
`TauCeti.Topology.Sheaves.SupportedCohomology`.

## Main declarations

* `CategoryTheory.Sheaf.supportedSubmodule F S W`: the `R`-submodule `Γ_S(W, F)`;
* `TopologicalSpace.Closeds.supportedFreeModuleSheafFunctor R S`: the functor `W ↦ Q_S(W)`, and
  `TopologicalSpace.Closeds.supportedFreeModuleSheafHomEquiv`, the `R`-linear equivalence
  `(Q_S(W) ⟶ F) ≃ₗ[R] Γ_S(W, F)`, natural in `F` and compatible with restriction;
* `CategoryTheory.Sheaf.supportedModuleH F S W n`: the `R`-module `H_Sⁿ(W, F)`, and
  `CategoryTheory.Sheaf.supportedModuleHPresheaf F S n`, the presheaf of `R`-modules
  `W ↦ H_Sⁿ(W, F)`;
* `CategoryTheory.Sheaf.supportedModuleHZeroEquiv`: `H_S⁰(W, F) ≃ₗ[R] Γ_S(W, F)`, natural in `F`
  and compatible with restriction;
* `CategoryTheory.Sheaf.subsingleton_supportedModuleH_of_le_compl`: `H_Sⁿ(W, F) = 0` when `W` is
  disjoint from `S`;
* `CategoryTheory.Sheaf.existsUnique_mem_supportedSubmodule_map_eq`: excision for sections
  supported in `S`;
* `TopologicalSpace.Closeds.isIso_supportedFreeModuleSheafFunctor_map`: excision for the sheaves
  `Q_S(W)`;
* `CategoryTheory.Sheaf.supportedModuleHExcisionEquiv`: excision
  `H_Sⁿ(W, F) ≃ₗ[R] H_Sⁿ(W', F)` when `S ∩ W ⊆ W'`;
* `TopologicalSpace.Closeds.supportedFreeModuleSheafSequence_shortExact`: for `Z ≤ S`, the sequence
  `0 ⟶ Q_S(W ∖ Z) ⟶ Q_S(W) ⟶ Q_Z(W) ⟶ 0` is short exact;
* `CategoryTheory.Sheaf.supportedModuleHPresheafMap` and `CategoryTheory.Sheaf.supportedModuleHδ`:
  for `Z ≤ S`, the morphism of presheaves `H_Zⁿ(-, F) ⟶ H_Sⁿ(-, F)` and the connecting map
  `H_Sⁿ(W ∖ Z, F) ⟶ H_Zⁿ⁺¹(W, F)` of the long exact sequence of supports, whose exactness is
  `CategoryTheory.Sheaf.exact_supportedModuleHPresheafMap_app_supportedModuleHPresheaf_map`,
  `CategoryTheory.Sheaf.exact_supportedModuleHPresheaf_map_supportedModuleHδ` and
  `CategoryTheory.Sheaf.exact_supportedModuleHδ_supportedModuleHPresheafMap_app`;
* `CategoryTheory.Sheaf.supportedModuleHTopZeroEquiv`: `H⁰(W, F) ≃ₗ[R] F(W)` for supports in the
  whole space, and `CategoryTheory.Sheaf.supportedModuleHSectionsδ`, the degree-zero connecting
  map `F(W ∖ Z) ⟶ H_Z¹(W, F)`, whose exactness is
  `CategoryTheory.Sheaf.exact_map_supportedModuleHSectionsδ` and
  `CategoryTheory.Sheaf.exact_supportedModuleHSectionsδ_supportedModuleHPresheafMap_app`;
* `CategoryTheory.Sheaf.supportedModuleHOneEquiv`: `F(W ∖ Z) / F(W) ≃ₗ[R] H_Z¹(W, F)` when
  `H¹(W, F) = 0`;
* `CategoryTheory.Sheaf.supportedModuleHPresheafPostcomp` and
  `CategoryTheory.Sheaf.isIso_supportedModuleHPresheafPostcomp`: presheaf Yoneda postcomposition
  by an `Ext` class, its compatibility with support enlargement and functoriality, and its
  sectionwise bijectivity criterion for being an isomorphism.

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
* M. Kashiwara and P. Schapira, *Sheaves on Manifolds*, §2.3 and §2.6.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Abelian TauCeti TauCeti.CategoryTheory

universe u

variable {X : TopCat.{u}} (R : Type u) [CommRing R]

noncomputable section

namespace TopologicalSpace.Closeds

/-- The sheaf of `R`-modules `Q_S(W)`: the cokernel of the map `R_{W ∖ S} ⟶ R_W` of free sheaves of
`R`-modules induced by the inclusion `W ∖ S ⟶ W`. Its functoriality in `W` is induced by the
inclusions of pairs `(W', W' ∖ S) ⟶ (W, W ∖ S)`. -/
@[expose]
def supportedFreeModuleSheafFunctor (S : Closeds X) :
    Opens X ⥤ Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) where
  obj W := relativeFreeModuleYonedaSheaf _ R (S.complInclusion W)
  map {W' W} h := relativeCokernelMap (freeModuleYonedaSheafFunctor _ R) (S.complInclusion W')
    (S.complInclusion W) (homOfLE (inf_le_inf_right S.compl (leOfHom h))) h rfl
  map_id _ := relativeCokernelMap_id _ _
  map_comp _ _ := (relativeCokernelMap_comp _ _ _ _ _ _ _ _ _ _).symm

@[simp]
lemma supportedFreeModuleSheafFunctor_obj (S : Closeds X) (W : Opens X) :
    (supportedFreeModuleSheafFunctor R S).obj W =
      relativeFreeModuleYonedaSheaf _ R (S.complInclusion W) :=
  (rfl)

@[simp]
lemma supportedFreeModuleSheafFunctor_map (S : Closeds X) {W' W : Opens X} (h : W' ⟶ W) :
    (supportedFreeModuleSheafFunctor R S).map h =
      relativeCokernelMap (freeModuleYonedaSheafFunctor _ R) (S.complInclusion W')
        (S.complInclusion W) (homOfLE (inf_le_inf_right S.compl (leOfHom h))) h rfl :=
  (rfl)

end TopologicalSpace.Closeds

namespace CategoryTheory.Sheaf

variable {R} (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))

/-- The `R`-submodule `Γ_S(W, F)` of sections of `F` over `W` supported in the closed subset `S`,
that is, whose restriction to `W ∖ S` vanishes. -/
def supportedSubmodule (S : Closeds X) (W : Opens X) : Submodule R (F.obj.obj (op W)) :=
  LinearMap.ker (F.obj.map (S.complInclusion W).op).hom

@[simp]
lemma mem_supportedSubmodule_iff {S : Closeds X} {W : Opens X} {s : F.obj.obj (op W)} :
    s ∈ F.supportedSubmodule S W ↔ F.obj.map (S.complInclusion W).op s = 0 :=
  Iff.rfl

/-- A section is supported in `S` exactly when its support, the set of points at which its germ
is nonzero, lies in `S`. -/
lemma mem_supportedSubmodule_iff_sectionSupport_subset {S : Closeds X} {W : Opens X}
    {s : F.obj.obj (op W)} : s ∈ F.supportedSubmodule S W ↔
      TopCat.Presheaf.sectionSupport F.obj s ⊆ S :=
  TopCat.Presheaf.map_eq_zero_iff_sectionSupport_subset F S s

/-- A morphism of sheaves of modules maps sections supported in `S` to sections supported
in `S`. -/
lemma map_mem_supportedSubmodule {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)}
    (f : F ⟶ G) {S : Closeds X} {W : Opens X} {s : F.obj.obj (op W)}
    (hs : s ∈ F.supportedSubmodule S W) : f.hom.app (op W) s ∈ G.supportedSubmodule S W := by
  rw [mem_supportedSubmodule_iff] at hs ⊢
  simp [← NatTrans.naturality_apply, hs]

/-- The restriction of a section supported in `S` to a smaller open is supported in `S`. -/
lemma map_mem_supportedSubmodule_of_le {S : Closeds X} {W' W : Opens X} (h : W' ≤ W)
    {s : F.obj.obj (op W)} (hs : s ∈ F.supportedSubmodule S W) :
    F.obj.map (homOfLE h).op s ∈ F.supportedSubmodule S W' := by
  rw [mem_supportedSubmodule_iff] at hs ⊢
  -- both composites are the inclusion `W' ∖ S ⟶ W`
  simpa [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] using
    congr(F.obj.map (homOfLE (inf_le_inf_right S.compl h)).op $hs)

/-- Enlarging the closed support enlarges the submodule of supported sections. -/
@[gcongr]
lemma supportedSubmodule_mono {Z S : Closeds X} (hZS : Z ≤ S) (W : Opens X) :
    F.supportedSubmodule Z W ≤ F.supportedSubmodule S W := by
  intro s hs
  rw [mem_supportedSubmodule_iff] at hs ⊢
  have hcompl : S.compl ≤ Z.compl := Closeds.compl_anti hZS
  have hcomp : S.complInclusion W =
      homOfLE (inf_le_inf_left W hcompl) ≫
        Z.complInclusion W := Subsingleton.elim _ _
  rw [hcomp, op_comp, F.obj.map_comp]
  simp [hs]

end CategoryTheory.Sheaf

namespace TopologicalSpace.Closeds

/-- Morphisms `Q_S(W) ⟶ F` are `R`-linearly equivalent to the sections of `F` over `W` supported
in `S`. -/
def supportedFreeModuleSheafHomEquiv (S : Closeds X) (W : Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :
    ((supportedFreeModuleSheafFunctor R S).obj W ⟶ F) ≃ₗ[R] F.supportedSubmodule S W :=
  relativeFreeModuleYonedaSheafHomEquiv _ R (S.complInclusion W) F

@[simp]
lemma coe_supportedFreeModuleSheafHomEquiv_apply (S : Closeds X) (W : Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (g : (supportedFreeModuleSheafFunctor R S).obj W ⟶ F) :
    (supportedFreeModuleSheafHomEquiv R S W F g : F.obj.obj (op W)) =
      relativeFreeModuleYonedaSheafHomEquiv _ R (S.complInclusion W) F g :=
  (rfl)

/-- The equivalence `supportedFreeModuleSheafHomEquiv` is natural in the coefficient sheaf. -/
lemma coe_supportedFreeModuleSheafHomEquiv_comp (S : Closeds X) (W : Opens X)
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)}
    (g : (supportedFreeModuleSheafFunctor R S).obj W ⟶ F) (f : F ⟶ G) :
    (supportedFreeModuleSheafHomEquiv R S W G (g ≫ f) : G.obj.obj (op W)) =
      f.hom.app (op W) (supportedFreeModuleSheafHomEquiv R S W F g) :=
  relativeFreeModuleYonedaSheafHomEquiv_naturality_right _ R _ g f

/-- Under `supportedFreeModuleSheafHomEquiv`, precomposition with `Q_S(W') ⟶ Q_S(W)` is the
restriction of supported sections from `W` to `W'`. -/
lemma coe_supportedFreeModuleSheafHomEquiv_map_comp (S : Closeds X) {W' W : Opens X}
    (h : W' ⟶ W) (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (g : (supportedFreeModuleSheafFunctor R S).obj W ⟶ F) :
    (supportedFreeModuleSheafHomEquiv R S W' F ((supportedFreeModuleSheafFunctor R S).map h ≫ g) :
        F.obj.obj (op W')) =
      F.obj.map h.op (supportedFreeModuleSheafHomEquiv R S W F g) :=
  coe_relativeFreeModuleYonedaSheafHomEquiv_map_comp _ R _ _ _ _ _ F g

/-- On an open `W` disjoint from `S`, the sheaf `Q_S(W)` is zero. -/
lemma isZero_supportedFreeModuleSheafFunctor_obj (S : Closeds X) {W : Opens X}
    (hW : W ≤ S.compl) : IsZero ((supportedFreeModuleSheafFunctor R S).obj W) :=
  haveI : IsIso (S.complInclusion W) :=
    ⟨homOfLE (le_inf le_rfl hW), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  isZero_relativeCokernel _ _

end TopologicalSpace.Closeds

namespace CategoryTheory.Sheaf

variable {R} (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))

/-- The cohomology `H_Sⁿ(W, F)` of a sheaf of `R`-modules `F` on `W` with supports in the closed
subset `S`: the `R`-module `Extⁿ(Q_S(W), F)`. -/
abbrev supportedModuleH (S : Closeds X) (W : Opens X) (n : ℕ) : Type u :=
  Ext.{u} ((S.supportedFreeModuleSheafFunctor R).obj W) F n

/-- The presheaf of `R`-modules `W ↦ H_Sⁿ(W, F)`, whose restriction maps are induced by the maps
`Q_S(W') ⟶ Q_S(W)` for `W' ≤ W`. -/
@[expose]
def supportedModuleHPresheaf (S : Closeds X) (n : ℕ) : TopCat.Presheaf (ModuleCat.{u} R) X :=
  (S.supportedFreeModuleSheafFunctor R).op ⋙ (linearExtFunctor.{u} R _ n).flip.obj F

@[simp]
lemma supportedModuleHPresheaf_obj (S : Closeds X) (n : ℕ) (W : (Opens X)ᵒᵖ) :
    (F.supportedModuleHPresheaf S n).obj W = ModuleCat.of R (F.supportedModuleH S W.unop n) :=
  (rfl)

/-- The restriction maps of `supportedModuleHPresheaf` are precomposition with the maps
`Q_S(W') ⟶ Q_S(W)`. -/
@[simp]
lemma supportedModuleHPresheaf_map_apply (S : Closeds X) (n : ℕ) {W W' : (Opens X)ᵒᵖ}
    (h : W ⟶ W') (x : F.supportedModuleH S W.unop n) :
    (F.supportedModuleHPresheaf S n).map h x =
      (Ext.mk₀ ((S.supportedFreeModuleSheafFunctor R).map h.unop)).comp x (zero_add n) :=
  (rfl)

/-- The functor `F ↦ (W ↦ H_Sⁿ(W, F))` from sheaves of `R`-modules to presheaves of
`R`-modules. -/
@[expose]
def supportedModuleHPresheafFunctor (S : Closeds X) (n : ℕ) :
    Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⥤ TopCat.Presheaf (ModuleCat.{u} R) X :=
  (linearExtFunctor.{u} R _ n).flip ⋙
    (Functor.whiskeringLeft _ _ _).obj (S.supportedFreeModuleSheafFunctor R).op

@[simp]
lemma supportedModuleHPresheafFunctor_obj (S : Closeds X) (n : ℕ) :
    (supportedModuleHPresheafFunctor S n).obj F = F.supportedModuleHPresheaf S n :=
  (rfl)

/-- The maps of presheaves `H_Sⁿ(-, F) ⟶ H_Sⁿ(-, G)` induced by a morphism `f : F ⟶ G` are
postcomposition with `f`. -/
@[simp]
lemma supportedModuleHPresheafFunctor_map_app_apply (S : Closeds X) (n : ℕ)
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} (f : F ⟶ G) (W : (Opens X)ᵒᵖ)
    (x : F.supportedModuleH S W.unop n) :
    ((supportedModuleHPresheafFunctor S n).map f).app W x = x.comp (Ext.mk₀ f) (add_zero n) :=
  (rfl)

/-- If the maps `H_Sⁿ(W, F) ⟶ H_Sⁿ(W, G)` induced by `f : F ⟶ G` are bijective for every open
`W`, then `f` induces an isomorphism of presheaves `H_Sⁿ(-, F) ≅ H_Sⁿ(-, G)`. -/
theorem isIso_supportedModuleHPresheafFunctor_map (S : Closeds X) (n : ℕ)
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} (f : F ⟶ G)
    (h : ∀ W : Opens X, Function.Bijective ((Ext.mk₀ f).postcomp _ (add_zero n) :
      F.supportedModuleH S W n →+ G.supportedModuleH S W n)) :
    IsIso ((supportedModuleHPresheafFunctor S n).map f) := by
  have (W : (Opens X)ᵒᵖ) : IsIso (((supportedModuleHPresheafFunctor S n).map f).app W) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact h W.unop
  exact NatIso.isIso_of_isIso_app _

/-- The supported cohomology presheaf functor is additive in its coefficients. -/
instance additive_supportedModuleHPresheafFunctor (S : Closeds X) (n : ℕ) :
    (supportedModuleHPresheafFunctor (R := R) S n).Additive where
  map_add {F G f g} := by
    apply NatTrans.ext
    funext W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    -- Normalize the domain before introducing a class: otherwise its type retains
    -- the opaque composite functor, hiding the Ext group from rewriting.
    change ∀ x : F.supportedModuleH S W.unop n,
      x.comp (Ext.mk₀ (f + g)) (add_zero n) =
        x.comp (Ext.mk₀ f) (add_zero n) + x.comp (Ext.mk₀ g) (add_zero n)
    intro x
    exact (congrArg (fun a : Ext.{u} F G 0 ↦ x.comp a (add_zero n))
      (Ext.mk₀_add f g)).trans (Ext.comp_add x _ _ _)

/-- Cohomology with supports in `S` vanishes on an open `W` disjoint from `S`. -/
theorem subsingleton_supportedModuleH_of_le_compl (S : Closeds X) {W : Opens X}
    (hW : W ≤ S.compl) (n : ℕ) : Subsingleton (F.supportedModuleH S W n) :=
  TauCeti.subsingleton_ext_of_isZero_left (S.isZero_supportedFreeModuleSheafFunctor_obj R hW) F n

/-- Degree-zero cohomology with supports in `S` is the module `Γ_S(W, F)` of sections supported
in `S`. -/
def supportedModuleHZeroEquiv (S : Closeds X) (W : Opens X) :
    F.supportedModuleH S W 0 ≃ₗ[R] F.supportedSubmodule S W :=
  relativeFreeModuleYonedaExtZeroEquiv _ R (S.complInclusion W) F

@[simp]
lemma coe_supportedModuleHZeroEquiv_apply (S : Closeds X) (W : Opens X)
    (x : F.supportedModuleH S W 0) :
    (F.supportedModuleHZeroEquiv S W x : F.obj.obj (op W)) =
      relativeFreeModuleYonedaExtZeroEquiv _ R (S.complInclusion W) F x :=
  (rfl)

/-- The identification of degree-zero cohomology with supported sections is natural in the
coefficient sheaf. -/
lemma coe_supportedModuleHZeroEquiv_naturality_right (S : Closeds X) (W : Opens X)
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} (f : F ⟶ G)
    (x : F.supportedModuleH S W 0) :
    (G.supportedModuleHZeroEquiv S W (x.comp (Ext.mk₀ f) (add_zero 0)) : G.obj.obj (op W)) =
      f.hom.app (op W) (F.supportedModuleHZeroEquiv S W x) :=
  coe_relativeFreeModuleYonedaExtZeroEquiv_comp_mk₀ _ R _ x f

/-- The identification of degree-zero cohomology with supported sections commutes with
restriction. -/
lemma coe_supportedModuleHZeroEquiv_map (S : Closeds X) {W W' : (Opens X)ᵒᵖ} (h : W ⟶ W')
    (x : F.supportedModuleH S W.unop 0) :
    (F.supportedModuleHZeroEquiv S W'.unop ((F.supportedModuleHPresheaf S 0).map h x) :
        F.obj.obj W') =
      F.obj.map h (F.supportedModuleHZeroEquiv S W.unop x) :=
  coe_relativeFreeModuleYonedaExtZeroEquiv_mk₀_comp _ R (S.complInclusion W'.unop)
    (S.complInclusion W.unop) _ h.unop rfl F x

end CategoryTheory.Sheaf

/-! ### Excision -/

namespace CategoryTheory.Sheaf

variable {R} (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))

/-- Excision for sections with supports: if `W' ≤ W` and `S ∩ W ⊆ W'` (that is,
`W ≤ W' ⊔ (X ∖ S)`), then every section over `W'` supported in `S` is the restriction of a unique
section over `W` supported in `S`, namely the one gluing it with zero on `W ∖ S`. -/
theorem existsUnique_mem_supportedSubmodule_map_eq {S : Closeds X} {W' W : Opens X} (h : W' ≤ W)
    (hW : W ≤ W' ⊔ S.compl) {s : F.obj.obj (op W')} (hs : s ∈ F.supportedSubmodule S W') :
    ∃! t : F.obj.obj (op W), t ∈ F.supportedSubmodule S W ∧ F.obj.map (homOfLE h).op t = s := by
  -- The statement only involves the underlying sheaf of abelian groups `G`, whose sections and
  -- restriction maps are definitionally those of `F`, so it is the abelian excision for `G`.
  let G := (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F
  have hmem {V : Opens X} {t : F.obj.obj (op V)} :
      t ∈ F.supportedSubmodule S V ↔ t ∈ G.supportedSections S V :=
    F.mem_supportedSubmodule_iff.trans G.mem_supportedSections_iff.symm
  obtain ⟨t, ⟨ht, hts⟩, hu⟩ := G.existsUnique_mem_supportedSections_map_eq h hW (hmem.1 hs)
  exact ⟨t, ⟨hmem.2 ht, hts⟩, fun t' ⟨ht', hts'⟩ ↦ hu t' ⟨hmem.1 ht', hts'⟩⟩

end CategoryTheory.Sheaf

namespace TopologicalSpace.Closeds

/-- Precomposing the map `Q_S(W') ⟶ Q_S(W)` with the quotient map `R_W' ⟶ Q_S(W')` is the
quotient map `R_W ⟶ Q_S(W)` precomposed with the map `R_W' ⟶ R_W`. -/
@[reassoc]
lemma cokernel_π_supportedFreeModuleSheafFunctor_map (S : Closeds X) {W' W : Opens X}
    (h : W' ⟶ W) :
    cokernel.π _ ≫ (S.supportedFreeModuleSheafFunctor R).map h =
      (freeModuleYonedaSheafFunctor _ R).map h ≫ cokernel.π _ :=
  cokernel_π_relativeCokernelMap _ _ _ _ _ _

/-- Excision for the sheaves `Q_S(W)`: if `W' ≤ W` and `S ∩ W ⊆ W'` (that is,
`W ≤ W' ⊔ (X ∖ S)`), the map `Q_S(W') ⟶ Q_S(W)` is an isomorphism. -/
theorem isIso_supportedFreeModuleSheafFunctor_map (S : Closeds X) {W' W : Opens X} (h : W' ≤ W)
    (hW : W ≤ W' ⊔ S.compl) : IsIso ((S.supportedFreeModuleSheafFunctor R).map (homOfLE h)) :=
  (isIso_relativeCokernelMap_freeModuleYonedaSheafFunctor_iff _ R _ _ _ _ _).2 fun F _ hs ↦
    F.existsUnique_mem_supportedSubmodule_map_eq h hW hs

end TopologicalSpace.Closeds

namespace CategoryTheory.Sheaf

variable {R} (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))

/-- Excision for cohomology with supports: if `W' ≤ W` and `S ∩ W ⊆ W'` (that is,
`W ≤ W' ⊔ (X ∖ S)`), restriction is an `R`-linear isomorphism
`H_Sⁿ(W, F) ≃ₗ[R] H_Sⁿ(W', F)`. -/
def supportedModuleHExcisionEquiv (S : Closeds X) {W' W : Opens X} (h : W' ≤ W)
    (hW : W ≤ W' ⊔ S.compl) (n : ℕ) :
    F.supportedModuleH S W n ≃ₗ[R] F.supportedModuleH S W' n :=
  have := S.isIso_supportedFreeModuleSheafFunctor_map R h hW
  TauCeti.extLinearEquivOfIso R
    (asIso ((S.supportedFreeModuleSheafFunctor R).map (homOfLE h))).symm (Iso.refl F) n

@[simp]
lemma supportedModuleHExcisionEquiv_apply (S : Closeds X) {W' W : Opens X} (h : W' ≤ W)
    (hW : W ≤ W' ⊔ S.compl) {n : ℕ} (x : F.supportedModuleH S W n) :
    F.supportedModuleHExcisionEquiv S h hW n x =
      (F.supportedModuleHPresheaf S n).map (homOfLE h).op x := by
  -- Keep the map `Q_S(W') ⟶ Q_S(W)` folded, so that `asIso_hom` applies.
  simp [supportedModuleHExcisionEquiv, supportedModuleHPresheaf_map_apply,
    -Closeds.supportedFreeModuleSheafFunctor_map]

end CategoryTheory.Sheaf

/-! ### The long exact sequence of supports -/

namespace TopologicalSpace.Closeds

variable {R} {Z S : Closeds X}

variable (R) in
/-- For closed subsets `Z ≤ S`, the natural map `Q_S(W) ⟶ Q_Z(W)` induced by the inclusions of
pairs `(W, W ∖ S) ⟶ (W, W ∖ Z)`. -/
def supportedFreeModuleSheafFunctorMap (hZS : Z ≤ S) :
    S.supportedFreeModuleSheafFunctor R ⟶ Z.supportedFreeModuleSheafFunctor R where
  app W := relativeCokernelMap (freeModuleYonedaSheafFunctor _ R) (S.complInclusion W)
    (Z.complInclusion W) (homOfLE (inf_le_inf_left W (Closeds.compl_anti hZS))) (𝟙 W) rfl
  -- both composites are induced by morphisms of pairs `(W', W' ∖ S) ⟶ (W, W ∖ Z)`, which agree
  -- because `Opens X` is a thin category
  naturality W' W h :=
    (relativeCokernelMap_comp _ (S.complInclusion W) (Z.complInclusion W) _ (𝟙 W)
      rfl (S.complInclusion W') _ h _).trans
    (relativeCokernelMap_comp _ (Z.complInclusion W') (Z.complInclusion W) _ h _
      (S.complInclusion W') _ (𝟙 W') rfl).symm

/-- The component of the map between relative free module sheaves is the map of cokernels. -/
lemma supportedFreeModuleSheafFunctorMap_app (hZS : Z ≤ S) (W : Opens X) :
    (supportedFreeModuleSheafFunctorMap R hZS).app W =
      relativeCokernelMap (freeModuleYonedaSheafFunctor _ R) (S.complInclusion W)
        (Z.complInclusion W) (homOfLE (inf_le_inf_left W (Closeds.compl_anti hZS))) (𝟙 W) rfl :=
  (rfl)

@[simp, reassoc]
lemma cokernel_π_supportedFreeModuleSheafFunctorMap_app (hZS : Z ≤ S) (W : Opens X) :
    cokernel.π _ ≫ (supportedFreeModuleSheafFunctorMap R hZS).app W = cokernel.π _ := by
  refine (cokernel_π_relativeCokernelMap _ _ _ _ _ _).trans ?_
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

@[simp]
lemma supportedFreeModuleSheafFunctorMap_refl (Z : Closeds X) :
    supportedFreeModuleSheafFunctorMap R (le_refl Z) = 𝟙 _ :=
  NatTrans.ext <| funext fun W ↦ relativeCokernelMap_id _ (Z.complInclusion W)

@[reassoc (attr := simp)]
lemma supportedFreeModuleSheafFunctorMap_comp {T : Closeds X} (hZS : Z ≤ S) (hST : S ≤ T) :
    supportedFreeModuleSheafFunctorMap R hST ≫ supportedFreeModuleSheafFunctorMap R hZS =
      supportedFreeModuleSheafFunctorMap R (hZS.trans hST) :=
  -- the composite morphism of pairs is the one for `Z ≤ T`, as `Opens X` is a thin category
  NatTrans.ext <| funext fun W ↦ relativeCokernelMap_comp _ (S.complInclusion W)
    (Z.complInclusion W) _ (𝟙 W) rfl (T.complInclusion W) _ (𝟙 W) rfl

/-- For closed subsets `Z ≤ S` and an open `W`, the composite `Q_S(W ∖ Z) ⟶ Q_S(W) ⟶ Q_Z(W)`
vanishes. -/
@[reassoc]
lemma supportedFreeModuleSheafFunctor_map_comp_supportedFreeModuleSheafFunctorMap_app
    (hZS : Z ≤ S) (W : Opens X) :
    (S.supportedFreeModuleSheafFunctor R).map (Z.complInclusion W) ≫
      (supportedFreeModuleSheafFunctorMap R hZS).app W = 0 :=
  TauCeti.comp_eq_zero_of_epi (π₁ := cokernel.π ((freeModuleYonedaSheafFunctor _ R).map
    (S.complInclusion (W ⊓ Z.compl)))) inferInstance (cokernel.condition _)
    (cokernel_π_supportedFreeModuleSheafFunctor_map R S _)
    (cokernel_π_supportedFreeModuleSheafFunctorMap_app hZS W)

variable (R) in
/-- For closed subsets `Z ≤ S` and an open `W`, the sequence `Q_S(W ∖ Z) ⟶ Q_S(W) ⟶ Q_Z(W)`, whose
first map comes from the inclusion `W ∖ Z ⟶ W` and whose second map compares the supports. -/
abbrev supportedFreeModuleSheafSequence (hZS : Z ≤ S) (W : Opens X) :
    ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :=
  ShortComplex.mk ((S.supportedFreeModuleSheafFunctor R).map (Z.complInclusion W))
    ((supportedFreeModuleSheafFunctorMap R hZS).app W)
    (supportedFreeModuleSheafFunctor_map_comp_supportedFreeModuleSheafFunctorMap_app hZS W)

variable (R) in
/-- For closed subsets `Z ≤ S` and an open `W`, the sequence
`0 ⟶ Q_S(W ∖ Z) ⟶ Q_S(W) ⟶ Q_Z(W) ⟶ 0` is short exact. It is the sequence of relative free
sheaves of the triple `(W ∖ Z) ∖ S ⟶ W ∖ Z ⟶ W`, as `(W ∖ Z) ∖ S = W ∖ S`. -/
lemma supportedFreeModuleSheafSequence_shortExact (hZS : Z ≤ S) (W : Opens X) :
    (supportedFreeModuleSheafSequence R hZS W).ShortExact := by
  let P := freeModuleYonedaSheafFunctor (Opens.grothendieckTopology X) R
  -- the inclusion `(W ∖ Z) ∖ S ⟶ W ∖ S` is an isomorphism of opens
  let e : W ⊓ Z.compl ⊓ S.compl ⟶ W ⊓ S.compl := homOfLE (inf_le_inf_right S.compl inf_le_left)
  have : IsIso e := homOfLE_isIso_of_eq _ (by rw [inf_assoc,
    inf_eq_right.2 (Closeds.compl_anti hZS)])
  -- the two composites `(W ∖ Z) ∖ S ⟶ W` agree in the thin category `Opens X`
  have hk : P.map (S.complInclusion (W ⊓ Z.compl) ≫ Z.complInclusion W) =
      P.map e ≫ P.map (S.complInclusion W) := by
    rw [← P.map_comp]
    rfl
  exact TauCeti.shortExact_of_isColimit_cokernelCofork (P.map_comp _ _).symm inferInstance
    (cokernelIsCokernel _) (isCokernelEpiComp (cokernelIsCokernel _) _ hk) (cokernelIsCokernel _)
    (cokernel_π_supportedFreeModuleSheafFunctor_map R S _)
    (cokernel_π_supportedFreeModuleSheafFunctorMap_app hZS W)

end TopologicalSpace.Closeds

namespace CategoryTheory.Sheaf

variable {R} (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) {Z S : Closeds X}

/-- For closed subsets `Z ≤ S`, the morphism of presheaves `H_Zⁿ(-, F) ⟶ H_Sⁿ(-, F)` enlarging
the support, induced by the maps `Q_S(W) ⟶ Q_Z(W)`. -/
def supportedModuleHPresheafMap (hZS : Z ≤ S) (n : ℕ) :
    F.supportedModuleHPresheaf Z n ⟶ F.supportedModuleHPresheaf S n :=
  Functor.whiskerRight (NatTrans.op (Closeds.supportedFreeModuleSheafFunctorMap R hZS))
    ((linearExtFunctor.{u} R _ n).flip.obj F)

@[simp]
lemma supportedModuleHPresheafMap_app_apply (hZS : Z ≤ S) (n : ℕ) (W : (Opens X)ᵒᵖ)
    (x : F.supportedModuleH Z W.unop n) :
    (F.supportedModuleHPresheafMap hZS n).app W x =
      (Ext.mk₀ ((Closeds.supportedFreeModuleSheafFunctorMap R hZS).app W.unop)).comp x
        (zero_add n) :=
  (rfl)

lemma supportedModuleHPresheafMap_refl_app_apply (Z : Closeds X) (n : ℕ) (W : (Opens X)ᵒᵖ)
    (x : F.supportedModuleH Z W.unop n) :
    (F.supportedModuleHPresheafMap (le_refl Z) n).app W x = x := by
  rw [supportedModuleHPresheafMap_app_apply, Closeds.supportedFreeModuleSheafFunctorMap_refl,
    NatTrans.id_app, Ext.mk₀_id_comp]

lemma supportedModuleHPresheafMap_app_supportedModuleHPresheafMap_app {T : Closeds X}
    (hZS : Z ≤ S) (hST : S ≤ T) (n : ℕ) (W : (Opens X)ᵒᵖ) (x : F.supportedModuleH Z W.unop n) :
    (F.supportedModuleHPresheafMap hST n).app W ((F.supportedModuleHPresheafMap hZS n).app W x) =
      (F.supportedModuleHPresheafMap (hZS.trans hST) n).app W x := by
  simp only [supportedModuleHPresheafMap_app_apply]
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← NatTrans.comp_app,
    Closeds.supportedFreeModuleSheafFunctorMap_comp]

@[simp]
lemma supportedModuleHPresheafMap_refl (Z : Closeds X) (n : ℕ) :
    F.supportedModuleHPresheafMap (le_refl Z) n = 𝟙 _ := by
  ext W x
  exact F.supportedModuleHPresheafMap_refl_app_apply Z n W x

@[reassoc (attr := simp)]
lemma supportedModuleHPresheafMap_comp {T : Closeds X} (hZS : Z ≤ S) (hST : S ≤ T) (n : ℕ) :
    F.supportedModuleHPresheafMap hZS n ≫ F.supportedModuleHPresheafMap hST n =
      F.supportedModuleHPresheafMap (hZS.trans hST) n := by
  ext W x
  exact F.supportedModuleHPresheafMap_app_supportedModuleHPresheafMap_app hZS hST n W x

/-- Under `supportedModuleHZeroEquiv`, enlarging the support in degree zero is the inclusion of
`Γ_Z(W, F)` in `Γ_S(W, F)`. -/
lemma coe_supportedModuleHZeroEquiv_supportedModuleHPresheafMap_app (hZS : Z ≤ S) (W : Opens X)
    (x : F.supportedModuleH Z W 0) :
    (F.supportedModuleHZeroEquiv S W ((F.supportedModuleHPresheafMap hZS 0).app (op W) x) :
        F.obj.obj (op W)) =
      F.supportedModuleHZeroEquiv Z W x :=
  (coe_relativeFreeModuleYonedaExtZeroEquiv_mk₀_comp _ R (S.complInclusion W)
    (Z.complInclusion W) _ (𝟙 W) rfl F x).trans <| by
    rw [op_id, F.obj.map_id, ModuleCat.id_apply, coe_supportedModuleHZeroEquiv_apply]

/-- The connecting map `H_Sⁿ(W ∖ Z, F) ⟶ H_Zⁿ⁺¹(W, F)` of the long exact sequence of supports for
closed subsets `Z ≤ S`: the Yoneda product with the extension class of the short exact sequence
`0 ⟶ Q_S(W ∖ Z) ⟶ Q_S(W) ⟶ Q_Z(W) ⟶ 0`. -/
def supportedModuleHδ (hZS : Z ≤ S) (W : Opens X) {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    F.supportedModuleH S (W ⊓ Z.compl) n₀ →ₗ[R] F.supportedModuleH Z W n₁ :=
  Ext.precompOfLinear (Closeds.supportedFreeModuleSheafSequence_shortExact R hZS W).extClass R F h

lemma supportedModuleHδ_apply (hZS : Z ≤ S) (W : Opens X) {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : F.supportedModuleH S (W ⊓ Z.compl) n₀) :
    F.supportedModuleHδ hZS W h x =
      (Closeds.supportedFreeModuleSheafSequence_shortExact R hZS W).extClass.comp x h :=
  (rfl)

/-- The long exact sequence of supports
`⋯ ⟶ H_Zⁿ(W, F) ⟶ H_Sⁿ(W, F) ⟶ H_Sⁿ(W ∖ Z, F) ⟶ H_Zⁿ⁺¹(W, F) ⟶ ⋯` for closed subsets `Z ≤ S` is
exact at `H_Sⁿ(W, F)`: a class with supports in `S` comes from a class with supports in `Z`
exactly when it restricts to zero on `W ∖ Z`. -/
theorem exact_supportedModuleHPresheafMap_app_supportedModuleHPresheaf_map (hZS : Z ≤ S)
    (W : Opens X) (n : ℕ) :
    Function.Exact ((F.supportedModuleHPresheafMap hZS n).app (op W))
      ((F.supportedModuleHPresheaf S n).map (Z.complInclusion W).op) :=
  TauCeti.exact_precomp (Closeds.supportedFreeModuleSheafSequence_shortExact R hZS W) F n

/-- The long exact sequence of supports for closed subsets `Z ≤ S` is exact at
`H_Sⁿ(W ∖ Z, F)`: the kernel of the connecting map consists of the restrictions of classes on `W`
with supports in `S`. -/
theorem exact_supportedModuleHPresheaf_map_supportedModuleHδ (hZS : Z ≤ S) (W : Opens X)
    {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact ((F.supportedModuleHPresheaf S n₀).map (Z.complInclusion W).op)
      (F.supportedModuleHδ hZS W h) :=
  TauCeti.exact_precomp₁ (Closeds.supportedFreeModuleSheafSequence_shortExact R hZS W) F n₀ n₁ h

/-- The long exact sequence of supports for closed subsets `Z ≤ S` is exact at
`H_Zⁿ⁺¹(W, F)`: a class with supports in `Z` becomes zero with supports in `S` exactly when it
comes from `H_Sⁿ(W ∖ Z, F)` under the connecting map. -/
theorem exact_supportedModuleHδ_supportedModuleHPresheafMap_app (hZS : Z ≤ S) (W : Opens X)
    {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (F.supportedModuleHδ hZS W h)
      ((F.supportedModuleHPresheafMap hZS n₁).app (op W)) :=
  TauCeti.exact_precomp₃ (Closeds.supportedFreeModuleSheafSequence_shortExact R hZS W) F n₀ n₁ h

/-- The connecting maps `H_Sⁿ(W ∖ Z, F) ⟶ H_Zⁿ⁺¹(W, F)` of the long exact sequence of supports
commute with restriction to a smaller open `W' ≤ W`. -/
lemma supportedModuleHPresheaf_map_supportedModuleHδ (hZS : Z ≤ S) {W' W : Opens X} (h : W' ≤ W)
    {n₀ n₁ : ℕ} (hn : 1 + n₀ = n₁) (x : F.supportedModuleH S (W ⊓ Z.compl) n₀) :
    (F.supportedModuleHPresheaf Z n₁).map (homOfLE h).op (F.supportedModuleHδ hZS W hn x) =
      F.supportedModuleHδ hZS W' hn
        ((F.supportedModuleHPresheaf S n₀).map (homOfLE (inf_le_inf_right Z.compl h)).op x) := by
  -- restriction is a morphism of the short exact sequences `0 ⟶ Q_S(- ∖ Z) ⟶ Q_S(-) ⟶ Q_Z(-) ⟶ 0`
  let φ : Closeds.supportedFreeModuleSheafSequence R hZS W' ⟶
      Closeds.supportedFreeModuleSheafSequence R hZS W :=
    { τ₁ := (S.supportedFreeModuleSheafFunctor R).map (homOfLE (inf_le_inf_right Z.compl h))
      τ₂ := (S.supportedFreeModuleSheafFunctor R).map (homOfLE h)
      τ₃ := (Z.supportedFreeModuleSheafFunctor R).map (homOfLE h)
      comm₁₂ := by
        -- both composites are induced by the inclusion `W' ∖ Z ⟶ W` in the thin category `Opens X`
        simp only [← Functor.map_comp]
        rfl
      comm₂₃ := (Closeds.supportedFreeModuleSheafFunctorMap R hZS).naturality (homOfLE h) }
  simp only [supportedModuleHPresheaf_map_apply, supportedModuleHδ_apply, Quiver.Hom.unop_op]
  exact (Closeds.supportedFreeModuleSheafSequence_shortExact R hZS W').mk₀_τ₃_comp_extClass_comp
    (Closeds.supportedFreeModuleSheafSequence_shortExact R hZS W) φ hn x

/-- The connecting maps of the long exact sequences of supports for `Z ≤ S` and for `Z' ≤ S`,
where `Z ≤ Z'`, commute with enlarging the support from `Z` to `Z'` and restricting from `W ∖ Z`
to `W ∖ Z'`. -/
lemma supportedModuleHPresheafMap_app_supportedModuleHδ {Z' : Closeds X} (hZZ' : Z ≤ Z')
    (hZ'S : Z' ≤ S) (W : Opens X) {n₀ n₁ : ℕ} (hn : 1 + n₀ = n₁)
    (x : F.supportedModuleH S (W ⊓ Z.compl) n₀) :
    (F.supportedModuleHPresheafMap hZZ' n₁).app (op W)
        (F.supportedModuleHδ (hZZ'.trans hZ'S) W hn x) =
      F.supportedModuleHδ hZ'S W hn ((F.supportedModuleHPresheaf S n₀).map
        (homOfLE (inf_le_inf_left W (Closeds.compl_anti hZZ'))).op x) := by
  -- enlarging the support is a morphism of the short exact sequences
  -- `0 ⟶ Q_S(W ∖ Z') ⟶ Q_S(W) ⟶ Q_Z'(W) ⟶ 0` and `0 ⟶ Q_S(W ∖ Z) ⟶ Q_S(W) ⟶ Q_Z(W) ⟶ 0`
  let φ : Closeds.supportedFreeModuleSheafSequence R hZ'S W ⟶
      Closeds.supportedFreeModuleSheafSequence R (hZZ'.trans hZ'S) W :=
    { τ₁ := (S.supportedFreeModuleSheafFunctor R).map
        (homOfLE (inf_le_inf_left W (Closeds.compl_anti hZZ')))
      τ₂ := 𝟙 _
      τ₃ := (Closeds.supportedFreeModuleSheafFunctorMap R hZZ').app W
      comm₁₂ := by
        -- both composites are induced by the inclusion `W ∖ Z' ⟶ W` in the thin category `Opens X`
        rw [Category.comp_id, ← Functor.map_comp]
        rfl
      comm₂₃ := by
        rw [Category.id_comp, ← NatTrans.comp_app,
          Closeds.supportedFreeModuleSheafFunctorMap_comp] }
  simp only [supportedModuleHPresheafMap_app_apply, supportedModuleHPresheaf_map_apply,
    supportedModuleHδ_apply]
  -- `φ.τ₁` is the map `Q_S(W ∖ Z') ⟶ Q_S(W ∖ Z)` of the restriction on the right
  exact (Closeds.supportedFreeModuleSheafSequence_shortExact R hZ'S W).mk₀_τ₃_comp_extClass_comp
    (Closeds.supportedFreeModuleSheafSequence_shortExact R (hZZ'.trans hZ'S) W) φ hn x

/-! ### The long exact sequence of supports in degree zero -/

/-- Every section is supported in the whole space, since a sheaf has no nonzero sections over the
empty set. -/
@[simp]
lemma supportedSubmodule_top (W : Opens X) : F.supportedSubmodule ⊤ W = ⊤ := by
  refine eq_top_iff.2 fun s _ ↦ ?_
  rw [mem_supportedSubmodule_iff]
  have hW : W ⊓ (⊤ : Closeds X).compl = ⊥ := by
    ext x
    simp [Closeds.compl]
  exact congr($(((TopCat.Sheaf.isTerminalOfEqEmpty F hW).isZero.eq_of_tgt
    (F.obj.map ((⊤ : Closeds X).complInclusion W).op) 0)) s)

/-- Degree-zero cohomology with supports in the whole space is the module `F(W)` of all
sections. -/
def supportedModuleHTopZeroEquiv (W : Opens X) :
    F.supportedModuleH ⊤ W 0 ≃ₗ[R] F.obj.obj (op W) :=
  (F.supportedModuleHZeroEquiv ⊤ W).trans
    ((LinearEquiv.ofEq _ _ (F.supportedSubmodule_top W)).trans Submodule.topEquiv)

@[simp]
lemma supportedModuleHTopZeroEquiv_apply (W : Opens X) (x : F.supportedModuleH ⊤ W 0) :
    F.supportedModuleHTopZeroEquiv W x = F.supportedModuleHZeroEquiv ⊤ W x :=
  (rfl)

/-- The identification of degree-zero cohomology with supports in the whole space with the
sections commutes with restriction. -/
lemma supportedModuleHTopZeroEquiv_map {W W' : (Opens X)ᵒᵖ} (h : W ⟶ W')
    (x : F.supportedModuleH ⊤ W.unop 0) :
    F.supportedModuleHTopZeroEquiv W'.unop ((F.supportedModuleHPresheaf ⊤ 0).map h x) =
      F.obj.map h (F.supportedModuleHTopZeroEquiv W.unop x) :=
  F.coe_supportedModuleHZeroEquiv_map ⊤ h x

/-- Restriction of sections, read through the identification of degree-zero cohomology with
supports in the whole space with the sections, is restriction of `H⁰`. -/
lemma supportedModuleHTopZeroEquiv_symm_map {W W' : (Opens X)ᵒᵖ} (h : W ⟶ W')
    (s : F.obj.obj W) :
    (F.supportedModuleHPresheaf ⊤ 0).map h ((F.supportedModuleHTopZeroEquiv W.unop).symm s) =
      (F.supportedModuleHTopZeroEquiv W'.unop).symm (F.obj.map h s) :=
  (LinearEquiv.eq_symm_apply _).2 ((F.supportedModuleHTopZeroEquiv_map h _).trans
    (congrArg _ (LinearEquiv.apply_symm_apply _ s)))

/-- The connecting map `F(W ∖ Z) ⟶ H_Z¹(W, F)` of the long exact sequence of supports
`0 ⟶ Γ_Z(W, F) ⟶ F(W) ⟶ F(W ∖ Z) ⟶ H_Z¹(W, F) ⟶ H¹(W, F) ⟶ ⋯`: the connecting map
`CategoryTheory.Sheaf.supportedModuleHδ` for the supports `Z ≤ ⊤`, read through the
identification of `H⁰(W ∖ Z, F)` with the sections. Here `H¹(W, F)` is cohomology with supports in
the whole space `⊤`. -/
def supportedModuleHSectionsδ (Z : Closeds X) (W : Opens X) :
    F.obj.obj (op (W ⊓ Z.compl)) →ₗ[R] F.supportedModuleH Z W 1 :=
  F.supportedModuleHδ le_top W (add_zero 1) ∘ₗ
    (F.supportedModuleHTopZeroEquiv (W ⊓ Z.compl)).symm.toLinearMap

lemma supportedModuleHSectionsδ_apply (Z : Closeds X) (W : Opens X)
    (s : F.obj.obj (op (W ⊓ Z.compl))) :
    F.supportedModuleHSectionsδ Z W s =
      F.supportedModuleHδ le_top W (add_zero 1) ((F.supportedModuleHTopZeroEquiv _).symm s) :=
  (rfl)

/-- The long exact sequence of supports is exact at `F(W ∖ Z)`: a section on `W ∖ Z` has zero
connecting image in `H_Z¹(W, F)` exactly when it extends to `W`. -/
theorem exact_map_supportedModuleHSectionsδ (Z : Closeds X) (W : Opens X) :
    Function.Exact (F.obj.map (Z.complInclusion W).op) (F.supportedModuleHSectionsδ Z W) :=
  Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := F.supportedModuleHTopZeroEquiv W)
    (e₂ := F.supportedModuleHTopZeroEquiv (W ⊓ Z.compl)) (e₃ := LinearEquiv.refl R _)
    (f₁₂ := ((F.supportedModuleHPresheaf ⊤ 0).map (Z.complInclusion W).op).hom)
    (f₂₃ := F.supportedModuleHδ le_top W (add_zero 1))
    (g₁₂ := (F.obj.map (Z.complInclusion W).op).hom)
    (LinearMap.ext fun x ↦ (F.supportedModuleHTopZeroEquiv_map _ x).symm)
    (LinearMap.ext fun x ↦
      congrArg (F.supportedModuleHδ le_top W (add_zero 1))
        ((F.supportedModuleHTopZeroEquiv _).symm_apply_apply x))
    (F.exact_supportedModuleHPresheaf_map_supportedModuleHδ le_top W (add_zero 1))

/-- The long exact sequence of supports is exact at `H_Z¹(W, F)`: a class with supports in `Z`
vanishes in `H¹(W, F)` exactly when it is the connecting image of a section on `W ∖ Z`. -/
theorem exact_supportedModuleHSectionsδ_supportedModuleHPresheafMap_app (Z : Closeds X)
    (W : Opens X) :
    Function.Exact (F.supportedModuleHSectionsδ Z W)
      ((F.supportedModuleHPresheafMap (le_top : Z ≤ ⊤) 1).app (op W)) := by
  intro x
  rw [F.exact_supportedModuleHδ_supportedModuleHPresheafMap_app le_top W (add_zero 1) x]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨F.supportedModuleHTopZeroEquiv _ y, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨_, hs⟩⟩
  rw [supportedModuleHSectionsδ_apply, LinearEquiv.symm_apply_apply, hy]

/-- If `H¹(W, F) = 0`, every class in `H_Z¹(W, F)` is the connecting image of a section of `F` on
`W ∖ Z`. -/
theorem supportedModuleHSectionsδ_surjective (Z : Closeds X) (W : Opens X)
    [Subsingleton (F.supportedModuleH ⊤ W 1)] :
    Function.Surjective (F.supportedModuleHSectionsδ Z W) := fun x ↦
  (F.exact_supportedModuleHSectionsδ_supportedModuleHPresheafMap_app Z W x).1
    (Subsingleton.elim (α := F.supportedModuleH ⊤ W 1) _ _)

/-- If `H¹(W, F) = 0`, cohomology with supports in `Z` in degree one is the module of sections of
`F` on `W ∖ Z` modulo the restrictions of sections on `W`:
`F(W ∖ Z) / F(W) ≃ₗ[R] H_Z¹(W, F)`, induced by the connecting map
`CategoryTheory.Sheaf.supportedModuleHSectionsδ`. -/
def supportedModuleHOneEquiv (Z : Closeds X) (W : Opens X)
    [Subsingleton (F.supportedModuleH ⊤ W 1)] :
    (F.obj.obj (op (W ⊓ Z.compl)) ⧸ LinearMap.range (F.obj.map (Z.complInclusion W).op).hom)
      ≃ₗ[R] F.supportedModuleH Z W 1 :=
  (F.exact_map_supportedModuleHSectionsδ Z W).linearEquivOfSurjective
    (F.supportedModuleHSectionsδ_surjective Z W)

@[simp]
lemma supportedModuleHOneEquiv_mk (Z : Closeds X) (W : Opens X)
    [Subsingleton (F.supportedModuleH ⊤ W 1)] (s : F.obj.obj (op (W ⊓ Z.compl))) :
    F.supportedModuleHOneEquiv Z W (Submodule.Quotient.mk s) = F.supportedModuleHSectionsδ Z W s :=
  (rfl)

@[simp]
lemma supportedModuleHOneEquiv_symm_supportedModuleHSectionsδ (Z : Closeds X) (W : Opens X)
    [Subsingleton (F.supportedModuleH ⊤ W 1)] (s : F.obj.obj (op (W ⊓ Z.compl))) :
    (F.supportedModuleHOneEquiv Z W).symm (F.supportedModuleHSectionsδ Z W s) =
      Submodule.Quotient.mk s :=
  (F.exact_map_supportedModuleHSectionsδ Z W).linearEquivOfSurjective_symm_apply _ s

/-- The degree-zero connecting maps commute with restriction to a smaller open `W' ≤ W`. -/
lemma supportedModuleHPresheaf_map_supportedModuleHSectionsδ (Z : Closeds X) {W' W : Opens X}
    (h : W' ≤ W) (s : F.obj.obj (op (W ⊓ Z.compl))) :
    (F.supportedModuleHPresheaf Z 1).map (homOfLE h).op (F.supportedModuleHSectionsδ Z W s) =
      F.supportedModuleHSectionsδ Z W'
        (F.obj.map (homOfLE (inf_le_inf_right Z.compl h)).op s) := by
  rw [supportedModuleHSectionsδ_apply, supportedModuleHSectionsδ_apply,
    supportedModuleHPresheaf_map_supportedModuleHδ, supportedModuleHTopZeroEquiv_symm_map]

/-- The degree-zero connecting maps commute with enlarging the support from `Z` to `S`: the
connecting image in `H_Z¹(W, F)` of a section on `W ∖ Z`, viewed in `H_S¹(W, F)`, is the connecting
image of its restriction to `W ∖ S`. -/
lemma supportedModuleHPresheafMap_app_supportedModuleHSectionsδ (hZS : Z ≤ S) (W : Opens X)
    (s : F.obj.obj (op (W ⊓ Z.compl))) :
    (F.supportedModuleHPresheafMap hZS 1).app (op W) (F.supportedModuleHSectionsδ Z W s) =
      F.supportedModuleHSectionsδ S W
        (F.obj.map (homOfLE (inf_le_inf_left W (Closeds.compl_anti hZS))).op s) := by
  rw [supportedModuleHSectionsδ_apply, supportedModuleHSectionsδ_apply,
    supportedModuleHPresheafMap_app_supportedModuleHδ, supportedModuleHTopZeroEquiv_symm_map]

end CategoryTheory.Sheaf

/-! ### Yoneda postcomposition -/

namespace CategoryTheory.Sheaf

variable {R} (S : Closeds X)

/-- Extensionality for morphisms out of a supported cohomology presheaf, exposing the
`CategoryTheory.Sheaf.supportedModuleH` carrier directly. -/
lemma supportedModuleHPresheaf_hom_ext {S : Closeds X}
    {F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} {m : ℕ}
    {P : TopCat.Presheaf (ModuleCat.{u} R) X}
    {φ ψ : F.supportedModuleHPresheaf S m ⟶ P}
    (h : ∀ (W : (Opens X)ᵒᵖ) (x : F.supportedModuleH S W.unop m), φ.app W x = ψ.app W x) :
    φ = ψ := by
  ext W x
  exact h W x

/-- Evaluating a sum of morphisms of supported cohomology presheaves on a class adds their
values. -/
private lemma supportedModuleHPresheaf_add_app_apply {S₁ S₂ : Closeds X}
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} {m k : ℕ}
    (φ ψ : F.supportedModuleHPresheaf S₁ m ⟶ G.supportedModuleHPresheaf S₂ k)
    (W : (Opens X)ᵒᵖ) (x : F.supportedModuleH S₁ W.unop m) :
    (φ + ψ).app W x = φ.app W x + ψ.app W x :=
  (rfl)

/-- Evaluating a composite of morphisms out of a supported cohomology presheaf on a class applies
them successively. -/
lemma supportedModuleHPresheaf_comp_app_apply {S : Closeds X}
    {F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} {m : ℕ}
    {P₂ P₃ : TopCat.Presheaf (ModuleCat.{u} R) X}
    (φ : F.supportedModuleHPresheaf S m ⟶ P₂) (ψ : P₂ ⟶ P₃)
    (W : (Opens X)ᵒᵖ) (x : F.supportedModuleH S W.unop m) :
    (φ ≫ ψ).app W x = ψ.app W (φ.app W x) := by
  rw [NatTrans.comp_app]
  -- `x` has type `F.supportedModuleH S W.unop m` rather than
  -- `(F.supportedModuleHPresheaf S m).obj W`, so `CategoryTheory.comp_apply` needs the
  -- presheaf-object domain type explicitly.
  exact CategoryTheory.comp_apply (φ.app W) (ψ.app W)
    (x : (F.supportedModuleHPresheaf S m).obj W)

/-- The morphism of presheaves `H_Sᵐ(-, F) ⟶ H_Sᵏ(-, G)` given by the Yoneda
product with an `Ext` class `α : Extⁿ(F, G)`, where `m + n = k`. For
`α = Ext.mk₀ f` this is the map induced by a morphism of sheaves `f : F ⟶ G`,
and for the extension class of a short exact sequence it is the connecting
morphism `CategoryTheory.Sheaf.supportedModuleHPresheafδ`. -/
def supportedModuleHPresheafPostcomp
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} {m n k : ℕ}
    (α : Ext.{u} F G n) (hk : m + n = k) :
    F.supportedModuleHPresheaf S m ⟶ G.supportedModuleHPresheaf S k where
  app W := ModuleCat.ofHom (Ext.postcompOfLinear α R
    ((S.supportedFreeModuleSheafFunctor R).obj W.unop) hk)
  naturality _ _ _ := by
    refine ModuleCat.hom_ext <| LinearMap.ext ?_
    -- Normalize the presheaf carrier and `ModuleCat.ofHom` before introducing `x` so
    -- `supportedModuleHPresheaf_map_apply` and `TauCeti.coe_postcompOfLinear` can rewrite.
    change ∀ x : F.supportedModuleH S _ m,
      Ext.postcompOfLinear α R _ hk ((F.supportedModuleHPresheaf S m).map _ x) =
        (G.supportedModuleHPresheaf S k).map _ (Ext.postcompOfLinear α R _ hk x)
    intro x
    simp only [TauCeti.coe_postcompOfLinear, AddMonoidHom.flip_apply,
      Ext.bilinearComp_apply_apply, supportedModuleHPresheaf_map_apply]
    exact Ext.comp_assoc _ x α (zero_add m) hk (by omega)

/-- Evaluating `CategoryTheory.Sheaf.supportedModuleHPresheafPostcomp` on an open `W` computes the
Yoneda product with `α`. -/
@[simp]
lemma supportedModuleHPresheafPostcomp_app_apply
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} {m n k : ℕ}
    (α : Ext.{u} F G n) (hk : m + n = k) (W : (Opens X)ᵒᵖ)
    (x : F.supportedModuleH S W.unop m) :
    (supportedModuleHPresheafPostcomp S α hk).app W x = x.comp α hk :=
  (rfl)

/-- Yoneda postcomposition with the zero `Ext` class is the zero morphism of presheaves. -/
@[simp]
lemma supportedModuleHPresheafPostcomp_zero
    (F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) {m n k : ℕ}
    (hk : m + n = k) :
    supportedModuleHPresheafPostcomp S (0 : Ext.{u} F G n) hk = 0 := by
  refine supportedModuleHPresheaf_hom_ext fun W x ↦ ?_
  rw [supportedModuleHPresheafPostcomp_app_apply, NatTrans.app_zero]
  exact Ext.comp_zero x _ _ _ hk

/-- Yoneda postcomposition is additive in the `Ext` class. -/
@[simp]
lemma supportedModuleHPresheafPostcomp_add
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} {m n k : ℕ}
    (α β : Ext.{u} F G n) (hk : m + n = k) :
    supportedModuleHPresheafPostcomp S (α + β) hk =
      supportedModuleHPresheafPostcomp S α hk + supportedModuleHPresheafPostcomp S β hk := by
  refine supportedModuleHPresheaf_hom_ext fun W x ↦ ?_
  simp only [supportedModuleHPresheaf_add_app_apply, supportedModuleHPresheafPostcomp_app_apply]
  exact Ext.comp_add x α β hk

/-- For a degree-zero class `Ext.mk₀ f`, Yoneda postcomposition is the map of
supported cohomology presheaves induced by `f`. -/
@[simp]
lemma supportedModuleHPresheafPostcomp_mk₀
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} (f : F ⟶ G) (n : ℕ) :
    supportedModuleHPresheafPostcomp S (Ext.mk₀ f) (add_zero n) =
      (supportedModuleHPresheafFunctor S n).map f :=
  supportedModuleHPresheaf_hom_ext fun W x ↦
    (supportedModuleHPresheafPostcomp_app_apply S (Ext.mk₀ f) (add_zero n) W x).trans
      (supportedModuleHPresheafFunctor_map_app_apply S n f W x).symm

/-- Successive Yoneda products with `α : Extⁿ(F, G)` and `β : Extⁿ'(G, H)` agree
with the Yoneda product with `α.comp β : Extᵖ(F, H)`, where `n + n' = p`. -/
@[reassoc]
lemma supportedModuleHPresheafPostcomp_comp
    {F G H : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} {m n n' k l p : ℕ}
    (α : Ext.{u} F G n) (β : Ext.{u} G H n') (hk : m + n = k) (hl : k + n' = l)
    (hp : n + n' = p) :
    supportedModuleHPresheafPostcomp S α hk ≫ supportedModuleHPresheafPostcomp S β hl =
      supportedModuleHPresheafPostcomp S (α.comp β hp) (by omega) := by
  refine supportedModuleHPresheaf_hom_ext fun W x ↦ ?_
  simp only [supportedModuleHPresheaf_comp_app_apply, supportedModuleHPresheafPostcomp_app_apply]
  exact Ext.comp_assoc x α β hk hp (by omega)

variable {S} in
/-- Enlarging the support from `Z` to `S` commutes with Yoneda postcomposition. -/
@[reassoc]
lemma supportedModuleHPresheafMap_supportedModuleHPresheafPostcomp {Z : Closeds X}
    (hZS : Z ≤ S) {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)}
    {m n k : ℕ} (α : Ext.{u} F G n) (hk : m + n = k) :
    F.supportedModuleHPresheafMap hZS m ≫ supportedModuleHPresheafPostcomp S α hk =
      supportedModuleHPresheafPostcomp Z α hk ≫ G.supportedModuleHPresheafMap hZS k := by
  refine supportedModuleHPresheaf_hom_ext fun W x ↦ ?_
  simp only [supportedModuleHPresheaf_comp_app_apply, supportedModuleHPresheafMap_app_apply,
    supportedModuleHPresheafPostcomp_app_apply]
  exact Ext.comp_assoc _ x α (zero_add m) hk (by omega)

variable {S} in
/-- Enlarging the support from `Z` to `S` is natural in the coefficient sheaf. -/
@[reassoc]
lemma supportedModuleHPresheafMap_naturality {Z : Closeds X} (hZS : Z ≤ S)
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} (f : F ⟶ G) (n : ℕ) :
    F.supportedModuleHPresheafMap hZS n ≫ (supportedModuleHPresheafFunctor S n).map f =
      (supportedModuleHPresheafFunctor Z n).map f ≫ G.supportedModuleHPresheafMap hZS n := by
  have h := supportedModuleHPresheafMap_supportedModuleHPresheafPostcomp
    hZS (Ext.mk₀ f) (add_zero n)
  simp only [supportedModuleHPresheafPostcomp_mk₀] at h
  exact h

/-- If the Yoneda products `H_Sᵐ(W, F) ⟶ H_Sᵏ(W, G)` with `α` are bijective for
every open `W`, then `CategoryTheory.Sheaf.supportedModuleHPresheafPostcomp` is
an isomorphism of presheaves. -/
theorem isIso_supportedModuleHPresheafPostcomp
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} {m n k : ℕ}
    (α : Ext.{u} F G n) (hk : m + n = k)
    (h : ∀ W : Opens X, Function.Bijective
      (α.postcomp ((S.supportedFreeModuleSheafFunctor R).obj W) hk)) :
    IsIso (supportedModuleHPresheafPostcomp S α hk) := by
  have (W : (Opens X)ᵒᵖ) : IsIso ((supportedModuleHPresheafPostcomp S α hk).app W) := by
    rw [ConcreteCategory.isIso_iff_bijective,
      funext (supportedModuleHPresheafPostcomp_app_apply S α hk W)]
    exact h W.unop
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory.Sheaf
