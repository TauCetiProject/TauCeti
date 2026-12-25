/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Map.ProjectiveResolution
import TauCeti.Algebra.Homology.Ext.Projective.Resolution
import TauCeti.CategoryTheory.Adjunction.Linear
import TauCeti.RepresentationTheory.Homological.GroupCohomology.ChangeOfGroups
import TauCeti.RepresentationTheory.Invariants

/-!
# From `Ext` groups to group cohomology

Mathlib's `groupCohomologyIsoExt` identifies the cohomology `Hⁿ(H, A)` of a representation `A` of
`H` over `k` with `Extⁿ(k, A)` in the category of representations. The first result of this file is
that the identification is natural in the group: for `f : G →* H` and `φ : Res_f A ⟶ B` it carries
Mathlib's change-of-group map `groupCohomology.map f φ n` to the action of the exact functor
`Res_f` on `Ext` groups, followed by `φ` (`MonoidHom.groupCohomologyIsoExt_hom_map`).

Now let `T : C ⥤ Rep k H` be an exact `k`-linear functor from an abelian category, `X` an object
of `C` and `η : k ⟶ T(X)` a morphism from the trivial representation, that is, an `H`-invariant
vector of `T(X)`. Evaluation at `η` is the map

`Extⁿ(X, V) ⟶ Extⁿ(T(X), T(V)) ⟶ Extⁿ(k, T(V)) ≅ Hⁿ(H, T(V))`

(`CategoryTheory.Functor.extToGroupCohomology`). In degree zero it sends `g : X ⟶ V` to the
invariant vector `η ≫ T(g)` of `T(V)`. It is natural in all the data:

* a morphism `p : X ⟶ X'` corresponds to moving `η` along `T(p)`;
* restriction along `f : G →* H` corresponds to the same invariant vector, seen as invariant under
  `G`;
* corestriction from a subgroup `S` of finite index in `H` corresponds to replacing an
  `S`-invariant vector `η` by `∑_{h ∈ H ⧸ S} h η`.

If `T` has an exact left adjoint `F` and `X = F(k)`, with `η` the unit of the adjunction, then
evaluation at `η` is an isomorphism `Extⁿ(F(k), V) ≅ Hⁿ(H, T(V))`.

## Main definitions

* `CategoryTheory.Functor.extToGroupCohomology`: evaluation at an invariant vector.

## Main results

* `MonoidHom.groupCohomologyIsoExt_hom_map`: `groupCohomologyIsoExt` is natural in the group.
* `CategoryTheory.Functor.extToGroupCohomology_mk₀_comp`,
  `CategoryTheory.Functor.extToGroupCohomology_comp_mk₀`: naturality in the two variables of `Ext`.
* `CategoryTheory.Functor.groupCohomologyMap_extToGroupCohomology`: compatibility with change of
  groups, and `CategoryTheory.Functor.groupCohomologyMap_id_extToGroupCohomology` with natural
  transformations of `T`.
* `CategoryTheory.Functor.corestriction_extToGroupCohomology`: compatibility with corestriction.
* `CategoryTheory.Functor.extToGroupCohomology_bijective`: bijectivity for an adjunction.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §8 and §9.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Rep

universe w u v' u'

variable {k G H : Type u} [CommRing k] [Group G] [Group H]

/-- **The comparison of group cohomology with `Ext` is natural in the group.** For a homomorphism
`f : G →* H` and a compatible map of coefficients `φ : Res_f A ⟶ B`, the change-of-group map
`Hⁿ(H, A) ⟶ Hⁿ(G, B)` corresponds to the map `Extⁿ(k, A) ⟶ Extⁿ(k, Res_f A)` given by the exact
functor `Res_f`, followed by postcomposition with `φ`. The trivial representation of `H` restricts
to the trivial representation of `G` by definition. -/
theorem MonoidHom.groupCohomologyIsoExt_hom_map (f : G →* H) {A : Rep.{u} k H} {B : Rep.{u} k G}
    (φ : res f A ⟶ B) (n : ℕ) (x : groupCohomology A n) :
    (groupCohomologyIsoExt B n).hom (groupCohomology.map f φ n x) =
      (((groupCohomologyIsoExt A n).hom x : Abelian.Ext (Rep.trivial k H k) A n).mapExactFunctor
        (Rep.resFunctor.{u} (k := k) f)).comp (Ext.mk₀ φ) (add_zero n) := by
  let P := Rep.barResolution k G
  let Q := Rep.barResolution k H
  let α : P.complex ⟶ ((resFunctor f).mapHomologicalComplex _).obj Q.complex :=
    TauCeti.Rep.barComplex.resChainMap f
  have hα : α.f 0 ≫ (resFunctor f).map (Q.π.f 0) = P.π.f 0 :=
    TauCeti.Rep.barComplex.resChainMap_f_zero_comp_π f
  -- The comparison of `Ext` with cocycles on a resolution involves the sign `ε` for both groups.
  let ε := ((n : ℤ) * (n + 1) / 2).negOnePow
  apply (ModuleCat.mono_iff_injective (P.extIsoHomologyLinearYonedaObj (R := k) B n).hom).1
    inferInstance
  -- By definition, `groupCohomologyIso` is `groupCohomologyIsoExt` followed by
  -- `extIsoHomologyLinearYonedaObj`, so its naturality is a statement about the left side.
  refine congr($(f.groupCohomologyIso_hom_naturality φ P Q α hα n) x).trans ?_
  -- Write the class of `x` as `extMk` of a cocycle `z` of `Hom(Q, A)`.
  let y : Abelian.Ext (Rep.trivial k H k) A n := (groupCohomologyIsoExt A n).hom x
  let KA := Q.complex.linearYonedaObj k A
  let KB := P.complex.linearYonedaObj k B
  let ψ : KA ⟶ KB := f.linearYonedaObjMap φ α
  obtain ⟨z, hy⟩ := Q.exists_extMk_iCycles_eq k n y
  have hx : (Q.extIsoHomologyLinearYonedaObj (R := k) A n).hom y = ε • KA.homologyπ n z := by
    rw [← hy, ProjectiveResolution.extIsoHomologyLinearYonedaObj_hom_extMk]
  -- The cocycle `φ ∘ z ∘ α` is the image of `z` under the cochain map.
  have hzψ : KB.iCycles n (HomologicalComplex.cyclesMap ψ n z) =
      α.f n ≫ (resFunctor f).map (KA.iCycles n z) ≫ φ :=
    Eq.trans congr($(HomologicalComplex.cyclesMap_i ψ n) z) (f.linearYonedaObjMap_f_apply φ α n _)
  have hr : (y.mapExactFunctor (resFunctor f)).comp (Ext.mk₀ φ) (add_zero n) =
      P.extMk (KB.iCycles n (HomologicalComplex.cyclesMap ψ n z)) (n + 1) rfl
        (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) _) := by
    rw [← hy, ProjectiveResolution.mapExactFunctor_extMk Q (resFunctor f) P α hα]
    refine (P.extMk_comp_mk₀ _ _ _ _ φ).trans ?_
    congr 1
    exact (Category.assoc _ _ _).trans hzψ.symm
  refine Eq.trans ?_ (congrArg (P.extIsoHomologyLinearYonedaObj (R := k) B n).hom hr).symm
  rw [ProjectiveResolution.extIsoHomologyLinearYonedaObj_hom_extMk P n
    (HomologicalComplex.cyclesMap ψ n z)]
  exact (congrArg (HomologicalComplex.homologyMap ψ n) hx).trans
    ((map_zsmul (HomologicalComplex.homologyMap ψ n).hom (ε : ℤ) _).trans
      (congrArg (ε • ·) congr($(HomologicalComplex.homologyπ_naturality ψ n) z)))

namespace CategoryTheory.Functor

variable {C : Type u'} [Category.{v'} C] [Abelian C] [HasExt.{w} C] [CategoryTheory.Linear k C]
  (T : C ⥤ Rep.{u} k H) [T.Additive] [T.Linear k] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] {X X' V : C} {n : ℕ}

/-- **Evaluation of `Ext` classes at an invariant vector.** For an exact linear functor `T` to the
representations of `H` and a morphism `η : k ⟶ T(X)`, this is the map
`Extⁿ(X, V) ⟶ Extⁿ(T(X), T(V)) ⟶ Extⁿ(k, T(V)) ≅ Hⁿ(H, T(V))`. -/
noncomputable def extToGroupCohomology (η : Rep.trivial k H k ⟶ T.obj X) (V : C) (n : ℕ) :
    Abelian.Ext.{w} X V n →ₗ[k] groupCohomology (T.obj V) n :=
  (groupCohomologyIsoExt (T.obj V) n).inv.hom ∘ₗ
    (Ext.mk₀ η).precompOfLinear k _ (zero_add n) ∘ₗ T.mapExtLinearMap k X V n

/-- In `Extⁿ(k, T(V))`, evaluation at `η` is precomposition of `T(e)` with `η`. -/
theorem groupCohomologyIsoExt_hom_extToGroupCohomology (η : Rep.trivial k H k ⟶ T.obj X)
    (e : Abelian.Ext.{w} X V n) :
    (groupCohomologyIsoExt (T.obj V) n).hom (T.extToGroupCohomology η V n e) =
      (Ext.mk₀ η).comp (e.mapExactFunctor T) (zero_add n) :=
  Iso.inv_hom_id_apply (groupCohomologyIsoExt (T.obj V) n) _

/-- In degree zero, evaluation at `η` sends the class of a morphism `g : X ⟶ V` to the class of the
invariant vector `η ≫ T(g)`. -/
theorem groupCohomologyIsoExt_hom_extToGroupCohomology_mk₀ (η : Rep.trivial k H k ⟶ T.obj X)
    (g : X ⟶ V) :
    (groupCohomologyIsoExt (T.obj V) 0).hom (T.extToGroupCohomology η V 0 (Ext.mk₀ g)) =
      Ext.mk₀ (η ≫ T.map g) := by
  rw [groupCohomologyIsoExt_hom_extToGroupCohomology, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

/-- Evaluation at an invariant vector is determined by its value in `Extⁿ(k, T(V))`. -/
private theorem extToGroupCohomology_eq_of {η : Rep.trivial k H k ⟶ T.obj X}
    {e : Abelian.Ext.{w} X V n} {x : groupCohomology (T.obj V) n}
    (h : (Ext.mk₀ η).comp (e.mapExactFunctor T) (zero_add n) =
      (groupCohomologyIsoExt (T.obj V) n).hom x) :
    T.extToGroupCohomology η V n e = x :=
  (groupCohomologyIsoExt (T.obj V) n).toLinearEquiv.injective
    ((T.groupCohomologyIsoExt_hom_extToGroupCohomology η e).trans h)

/-- Evaluation at `η` is natural in the first variable of `Ext`: precomposing with `p : X ⟶ X'`
amounts to moving `η` along `T(p)`. -/
theorem extToGroupCohomology_mk₀_comp (η : Rep.trivial k H k ⟶ T.obj X) (p : X ⟶ X')
    (e : Abelian.Ext.{w} X' V n) :
    T.extToGroupCohomology η V n ((Ext.mk₀ p).comp e (zero_add n)) =
      T.extToGroupCohomology (η ≫ T.map p) V n e := by
  refine T.extToGroupCohomology_eq_of ?_
  rw [groupCohomologyIsoExt_hom_extToGroupCohomology, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc]

/-- **Evaluation at an invariant vector commutes with change of groups.** Let `f : G →* H`, and let
`τ : T ⋙ Res_f ⟶ T'` be a natural transformation to an exact functor with values in the
representations of `G`. The change-of-group map given by `f` and `τ` carries evaluation at
`η : k ⟶ T(X)` to evaluation at the image of `η` in `T'(X)`. -/
theorem groupCohomologyMap_extToGroupCohomology (f : G →* H) {T' : C ⥤ Rep.{u} k G}
    [T'.Additive] [T'.Linear k] [PreservesFiniteLimits T'] [PreservesFiniteColimits T']
    (τ : T ⋙ resFunctor f ⟶ T')
    (η : Rep.trivial k H k ⟶ T.obj X) (e : Abelian.Ext.{w} X V n) :
    groupCohomology.map f (τ.app V) n (T.extToGroupCohomology η V n e) =
      T'.extToGroupCohomology ((resFunctor f).map η ≫ τ.app X) V n e := by
  refine (T'.extToGroupCohomology_eq_of ?_).symm
  rw [MonoidHom.groupCohomologyIsoExt_hom_map, groupCohomologyIsoExt_hom_extToGroupCohomology,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_mapExactFunctor,
    Ext.comp_assoc_of_third_deg_zero, Ext.mapExactFunctor_comp_mk₀_natTransApp]
  exact (Ext.mk₀_comp_mk₀_assoc _ _ _).symm

/-- Evaluation at an invariant vector commutes with a natural transformation `τ : T ⟶ T'` of exact
functors to the representations of `H`. This is `groupCohomologyMap_extToGroupCohomology` for the
identity of `H`, along which restriction is by definition the identity functor. -/
theorem groupCohomologyMap_id_extToGroupCohomology {T' : C ⥤ Rep.{u} k H}
    [T'.Additive] [T'.Linear k] [PreservesFiniteLimits T'] [PreservesFiniteColimits T']
    (τ : T ⟶ T') (η : Rep.trivial k H k ⟶ T.obj X) (e : Abelian.Ext.{w} X V n) :
    groupCohomology.map (MonoidHom.id H) (τ.app V) n (T.extToGroupCohomology η V n e) =
      T'.extToGroupCohomology (η ≫ τ.app X) V n e :=
  T.groupCohomologyMap_extToGroupCohomology (MonoidHom.id H) (T' := T') τ η e

/-- Evaluation at `η` is natural in the second variable of `Ext`. -/
theorem extToGroupCohomology_comp_mk₀ {V' : C} (η : Rep.trivial k H k ⟶ T.obj X)
    (e : Abelian.Ext.{w} X V n) (g : V ⟶ V') :
    T.extToGroupCohomology η V' n (e.comp (Ext.mk₀ g) (add_zero n)) =
      groupCohomology.map (MonoidHom.id H) (T.map g) n (T.extToGroupCohomology η V n e) := by
  refine T.extToGroupCohomology_eq_of ?_
  rw [MonoidHom.groupCohomologyIsoExt_hom_map, groupCohomologyIsoExt_hom_extToGroupCohomology,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
  -- Restriction along the identity is the identity functor.
  exact congrArg (Ext.comp · _ _) (Ext.id_mapExactFunctor _).symm

/-- **Evaluation at an invariant vector commutes with corestriction.** Let `S` be a subgroup of
finite index in `H`, let `η` be an `S`-invariant vector of `T(X)` and `ν` the `H`-invariant vector
`∑_{h ∈ H ⧸ S} h η`. Corestriction from `S` to `H` carries evaluation at `η` to evaluation at
`ν`. -/
theorem corestriction_extToGroupCohomology (S : Subgroup H) [S.FiniteIndex] [Fintype (H ⧸ S)]
    (η : Rep.trivial k S k ⟶ res S.subtype (T.obj X)) (ν : Rep.trivial k H k ⟶ T.obj X)
    (hν : ν.hom 1 = Representation.relNorm (T.obj X).ρ S (η.hom 1)) (e : Abelian.Ext.{w} X V n) :
    TauCeti.groupCohomology.corestriction S (T.obj V) n
        ((T ⋙ resFunctor S.subtype).extToGroupCohomology η V n e) =
      T.extToGroupCohomology ν V n e := by
  classical
  -- `ν` is the adjunct `k ⟶ Coind_S^H Res_S T(X)` of `η` followed by the trace: both send `1` to
  -- the relative norm of `η 1`.
  obtain rfl : resCoindToHom S.subtype (Rep.trivial k H k) (res S.subtype (T.obj X)) η ≫
      (coindResAdjunction.{u, u, u} k S).counit.app (T.obj X) = ν := by
    refine (Rep.trivialHomEquivInvariants _).injective (Subtype.ext ?_)
    rw [coe_trivialHomEquivInvariants_apply, coe_trivialHomEquivInvariants_apply, hν]
    exact S.resCoindToHom_comp_coindResAdjunction_counit_app_hom_apply.{u, u, u}
      (A := T.obj X) (B := Rep.trivial k H k) η (b := (1 : k)) fun _ ↦ rfl
  have : (coindFunctor.{u} k S.subtype).Linear k :=
    (resCoindAdjunction.{u} k S.subtype).right_adjoint_linear k
  let Φ := T ⋙ resFunctor.{u} (k := k) S.subtype ⋙ coindFunctor.{u} k S.subtype
  have : Φ.Linear k := inferInstanceAs
    ((T ⋙ resFunctor.{u} (k := k) S.subtype ⋙ coindFunctor.{u} k S.subtype).Linear k)
  let η' : Rep.trivial k H k ⟶ Φ.obj X :=
    resCoindToHom S.subtype (Rep.trivial k H k) (res S.subtype (T.obj X)) η
  -- Evaluation at the adjunct `η'` corresponds to evaluation at `η` under Shapiro's isomorphism.
  have hS : (groupCohomology.coindIso (res S.subtype (T.obj V)) n).hom
      (Φ.extToGroupCohomology η' V n e) =
        (T ⋙ resFunctor S.subtype).extToGroupCohomology η V n e := by
    rw [TauCeti.groupCohomology.coindIso_hom]
    exact (Φ.groupCohomologyMap_extToGroupCohomology S.subtype (T' := T ⋙ resFunctor S.subtype)
      (Functor.whiskerLeft (T ⋙ resFunctor S.subtype) (resCoindAdjunction k S.subtype).counit)
      η' e).trans
        (congrArg (fun t ↦ (T ⋙ resFunctor S.subtype).extToGroupCohomology t V n e)
          (res_map_resCoindToHom_comp_counit.{u, u, u, u} S.subtype (Rep.trivial k H k)
            (res S.subtype (T.obj X)) η))
  rw [← hS]
  exact congr($(TauCeti.groupCohomology.coindIso_hom_comp_corestriction S (T.obj V) n) _).trans
    (Φ.groupCohomologyMap_id_extToGroupCohomology (T' := T)
      (Functor.whiskerLeft T (coindResAdjunction.{u, u, u} k S).counit) η' e)

/-- **`Ext` out of the left adjoint of the trivial representation is group cohomology.** Let `F` be
an exact left adjoint of `T` and `i : F(k) ≅ X`. If `η : k ⟶ T(X)` is the adjunct of `i`, then
evaluation at `η` is an isomorphism `Extⁿ(X, V) ≅ Hⁿ(H, T(V))`. Only left exactness of `F` is a
hypothesis, since a left adjoint is right exact. -/
theorem extToGroupCohomology_bijective {F : Rep.{u} k H ⥤ C} [PreservesFiniteLimits F]
    (adj : F ⊣ T) (i : F.obj (Rep.trivial k H k) ≅ X) {η : Rep.trivial k H k ⟶ T.obj X}
    (hη : adj.homEquiv _ _ i.hom = η) (V : C) (n : ℕ) :
    Function.Bijective (T.extToGroupCohomology η V n) := by
  subst hη
  have := adj.left_adjoint_additive
  have : PreservesColimitsOfSize.{0, 0} F := adj.leftAdjoint_preservesColimits
  have h : ⇑(T.extToGroupCohomology (adj.homEquiv _ _ i.hom) V n) =
      (groupCohomologyIsoExt (T.obj V) n).symm.toLinearEquiv ∘ adj.extEquiv ∘
        TauCeti.extAddEquivOfIso i.symm (Iso.refl V) n := by
    funext e
    refine T.extToGroupCohomology_eq_of (Eq.trans ?_
      (Iso.inv_hom_id_apply (groupCohomologyIsoExt (T.obj V) n) _).symm)
    simp [Adjunction.extEquiv_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Adjunction.homEquiv_unit]
  rw [h]
  exact (LinearEquiv.bijective _).comp ((AddEquiv.bijective _).comp (AddEquiv.bijective _))

end CategoryTheory.Functor
