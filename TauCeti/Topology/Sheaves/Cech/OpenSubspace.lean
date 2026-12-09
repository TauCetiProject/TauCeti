/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.Opens
public import TauCeti.Topology.Sheaves.Cech.Excision
public import TauCeti.Topology.Sets.Compacts

/-!
# Čech cohomology with supports on an open subspace

Let `W` be an open subset of a topological space `X`, with inclusion `j : W ⟶ X`, and let `P` be
a presheaf on `X`, with restriction `P|_W = j⁻¹ P` to `W` (the presheaf `V ↦ P(j V)`). For a closed
subset `S` of `X` and the closed subset `T = j⁻¹ S` of `W`, a section of `P` over an open `V ⊆ W`
is supported in `S` exactly when, as a section of `P|_W`, it is supported in `T`: both conditions
say that it vanishes on `V ∖ S = V ∖ T`. So restricting the presheaf of sections supported in `S`
to `W` gives the presheaf of sections of `P|_W` supported in `T`,

`(Γ_S P)|_W ≅ Γ_T (P|_W)`

(`TopologicalSpace.Opens.supportedSectionsRestrictIso`), compatibly with the inclusions into
`P|_W`, with support enlargement and with maps of presheaves.

Combined with restriction to `W` on Čech cohomology this gives a map from the Čech cohomology of
`X` with supports in `S` to that of `W` with supports in `T`,

`Hⁿ_S(X; P) ⟶ Hⁿ_T(W; P|_W)`

(`TopologicalSpace.Opens.supportedCechCohomologyRestrict`), natural in the supports and in `P`.
When `S ⊆ W` it is an isomorphism (`TopologicalSpace.Opens.supportedCechCohomologyRestrictIso`):
this is excision (`TauCeti.Topology.isIso_cechCohomologyRestrict_supportedSections`) read on `W`.
So the cohomology of `X` with supports in a closed subset of `W` is computed by `P|_W` alone.

On a Hausdorff space, a compact subset `K` of `W` is a compact subset `j K` of `X` with
`j⁻¹ (j K) = K`. Composing the inverse of the isomorphism `Hⁿ_{j K}(X; P) ≅ Hⁿ_K(W; P|_W)` with
the structure map of the colimit defining compact supports, over all compact `K ⊆ W`, gives the
**extension by zero** map on Čech cohomology with compact supports,

`Hⁿ_c(W; P|_W) ⟶ Hⁿ_c(X; P)`

(`TopologicalSpace.Opens.compactSupportCechCohomologyExtend`). In Pardon's theory of virtual
fundamental cycles it is the comparison `Hⁿ_c(W; F) ⟶ Hⁿ_c(X; j_! F)` for a sheaf `F` on `W`, read
through `(j_! F)|_W ≅ F`, and Pardon's Lemma A.4.7 says that it is then an isomorphism; that is
not proved here. It is not an isomorphism for an arbitrary presheaf `P`: the compact subsets of
`X` meeting `X ∖ W` contribute to `Hⁿ_c(X; P)` and not to `Hⁿ_c(W; P|_W)`. For the constant sheaf
`ℤ` on `X = [0, 1]` and `W = (0, 1)`, the source is `ℤ` in degree `1` and the target is `ℤ` in
degree `0`.

## Main definitions

* `TopologicalSpace.Opens.supportedSectionsRestrictIso`: `(Γ_S P)|_W ≅ Γ_T (P|_W)` for
  `T = j⁻¹ S`.
* `TopologicalSpace.Opens.supportedCechCohomologyRestrict`: the restriction
  `Hⁿ_S(X; P) ⟶ Hⁿ_T(W; P|_W)`, and `TopologicalSpace.Opens.supportedCechCohomologyRestrictIso`,
  the same map as an isomorphism when `S ⊆ W`.
* `TopologicalSpace.Opens.compactSupportCechCohomologyExtend`: the extension by zero
  `Hⁿ_c(W; P|_W) ⟶ Hⁿ_c(X; P)`.

## Main results

* `TopologicalSpace.Opens.isIso_supportedCechCohomologyRestrict`: excision with supports, read on
  `W`: `Hⁿ_S(X; P) ≅ Hⁿ_T(W; P|_W)` when `S ⊆ W`.
* `TopologicalSpace.Opens.supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrict`:
  restriction commutes with support enlargement.
* `compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtend` (in the namespace
  `TopologicalSpace.Opens`): on the classes supported in a compact `K ⊆ W`, extension by zero is
  the inverse of restriction followed by the structure map of `j K`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Definitions A.3.5 and A.4.3 and Lemma A.4.7.
* M. Kashiwara and P. Schapira, *Sheaves on Manifolds*, §2.3 and §2.6, for sections with supports,
  extension by zero and their restriction to open subsets.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Topology TauCeti.Topology

universe u v w

namespace TopologicalSpace.Opens

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasKernels A] {X : TopCat.{u}}
  (W : Opens X)

attribute [local instance] Preadditive.hasEqualizers_of_hasKernels

section Sections

variable (S : Closeds X) (T : Closeds ((Opens.toTopCat X).obj W))
  (hT : (T : Set ((Opens.toTopCat X).obj W)) = W.inclusion' ⁻¹' S) (P : (Opens X)ᵒᵖ ⥤ A)

include hT in
/-- The image in `X` of an open `V ∖ T` of `W` misses `S`, for `T = j⁻¹ S`. -/
private theorem disjoint_functor_obj_inf_compl (V : Opens ((Opens.toTopCat X).obj W)) :
    Disjoint (W.isOpenEmbedding.isOpenMap.functor.obj (V ⊓ T.compl) : Set X) S := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hxS
  exact hx.2 (hT ▸ hxS)

include hT in
/-- The image in `X` of an open `V` of `W`, cut down to `X ∖ S`, lies in the image of `V ∖ T`, for
`T = j⁻¹ S`. -/
private theorem functor_obj_inf_compl_le (V : Opens ((Opens.toTopCat X).obj W)) :
    W.isOpenEmbedding.isOpenMap.functor.obj V ⊓ S.compl ≤
      W.isOpenEmbedding.isOpenMap.functor.obj (V ⊓ T.compl) := by
  rintro _ ⟨⟨x, hx, rfl⟩, hxS⟩
  exact ⟨x, ⟨hx, fun hxT ↦ hxS (by rwa [hT] at hxT)⟩, rfl⟩

/-- The restriction to `W` of a section of `P` supported in `S`, as a section of `P|_W` supported
in `T = j⁻¹ S`. -/
private def supportedSectionsRestrictHom :
    W.isOpenEmbedding.isOpenMap.functor.op ⋙ (supportedSections A S).obj P ⟶
      (supportedSections A T).obj (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) :=
  (KernelFork.IsLimit.lift' (isLimitSupportedSectionsObj T _)
    (Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
      ((supportedSectionsι A S).app P)) (by
      ext V
      exact supportedSectionsι_app_app_comp_map_eq_zero S P _
        (disjoint_functor_obj_inf_compl W S T hT V.unop))).val

@[reassoc]
private theorem supportedSectionsRestrictHom_comp_supportedSectionsι :
    supportedSectionsRestrictHom W S T hT P ≫
        (supportedSectionsι A T).app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) =
      Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
        ((supportedSectionsι A S).app P) :=
  (KernelFork.IsLimit.lift' _ _ _).property

private theorem isIso_supportedSectionsRestrictHom_app (V : Opens ((Opens.toTopCat X).obj W)) :
    IsIso ((supportedSectionsRestrictHom W S T hT P).app (op V)) := by
  -- the inverse lifts the inclusion of the sections of `P|_W` supported in `T` through the
  -- kernel defining the sections of `P` supported in `S`
  let Φ := W.isOpenEmbedding.isOpenMap.functor
  have hι : (supportedSectionsRestrictHom W S T hT P).app (op V) ≫
      ((supportedSectionsι A T).app (Φ.op ⋙ P)).app (op V) =
        ((supportedSectionsι A S).app P).app (op (Φ.obj V)) :=
    congr_app (supportedSectionsRestrictHom_comp_supportedSectionsι W S T hT P) (op V)
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (isLimitSupportedSectionsObjObj S P (Φ.obj V))
    (((supportedSectionsι A T).app (Φ.op ⋙ P)).app (op V)) (by
      have hg : S.complInclusion (Φ.obj V) =
          homOfLE (functor_obj_inf_compl_le W S T hT V) ≫ Φ.map (T.complInclusion V) :=
        Subsingleton.elim _ _
      rw [hg, op_comp, P.map_comp]
      exact (supportedSectionsι_app_app_comp_map_assoc T (Φ.op ⋙ P) V _).trans zero_comp)
  have hl : l ≫ ((supportedSectionsι A S).app P).app (op (Φ.obj V)) =
      ((supportedSectionsι A T).app (Φ.op ⋙ P)).app (op V) := hl
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono (((supportedSectionsι A S).app P).app (op (Φ.obj V))), Category.assoc, hl,
      hι, Category.id_comp]
  · rw [← cancel_mono (((supportedSectionsι A T).app (Φ.op ⋙ P)).app (op V)), Category.assoc, hι,
      hl, Category.id_comp]

/-- **Sections with supports restrict to sections with supports.** For a closed subset `S` of `X`
and `T = j⁻¹ S` its trace on the open subspace `W`, the restriction to `W` of the presheaf `Γ_S P`
of sections of `P` supported in `S` is the presheaf `Γ_T (P|_W)` of sections of `P|_W` supported
in `T`: over an open `V` of `W`, both are the sections of `P` over `j V` vanishing on
`j V ∖ S = j (V ∖ T)`. -/
def supportedSectionsRestrictIso :
    W.isOpenEmbedding.isOpenMap.functor.op ⋙ (supportedSections A S).obj P ≅
      (supportedSections A T).obj (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) :=
  have := fun V ↦ isIso_supportedSectionsRestrictHom_app W S T hT P (unop V)
  have := NatIso.isIso_of_isIso_app (supportedSectionsRestrictHom W S T hT P)
  asIso (supportedSectionsRestrictHom W S T hT P)

/-- The isomorphism `(Γ_S P)|_W ≅ Γ_T (P|_W)` commutes with the inclusions into `P|_W`. -/
@[reassoc (attr := simp)]
theorem supportedSectionsRestrictIso_hom_comp_supportedSectionsι :
    (W.supportedSectionsRestrictIso S T hT P).hom ≫
        (supportedSectionsι A T).app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) =
      Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
        ((supportedSectionsι A S).app P) :=
  supportedSectionsRestrictHom_comp_supportedSectionsι W S T hT P

/-- The inverse of `(Γ_S P)|_W ≅ Γ_T (P|_W)` commutes with the inclusions into `P|_W`. -/
@[reassoc (attr := simp)]
theorem supportedSectionsRestrictIso_inv_comp_whiskerLeft_supportedSectionsι :
    (W.supportedSectionsRestrictIso S T hT P).inv ≫
        Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
          ((supportedSectionsι A S).app P) =
      (supportedSectionsι A T).app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) := by
  rw [Iso.inv_comp_eq, supportedSectionsRestrictIso_hom_comp_supportedSectionsι]

/-- The isomorphism `(Γ_S P)|_W ≅ Γ_T (P|_W)` is natural in the presheaf `P`. -/
@[reassoc]
theorem supportedSectionsRestrictIso_hom_naturality {Q : (Opens X)ᵒᵖ ⥤ A} (α : P ⟶ Q) :
    Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
          ((supportedSections A S).map α) ≫
        (W.supportedSectionsRestrictIso S T hT Q).hom =
      (W.supportedSectionsRestrictIso S T hT P).hom ≫
        (supportedSections A T).map
          (Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op α) := by
  rw [← cancel_mono ((supportedSectionsι A T).app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ Q)),
    Category.assoc, Category.assoc, supportedSectionsRestrictIso_hom_comp_supportedSectionsι,
    (supportedSectionsι A T).naturality, Functor.id_map,
    supportedSectionsRestrictIso_hom_comp_supportedSectionsι_assoc, ← Functor.whiskerLeft_comp,
    ← Functor.whiskerLeft_comp, (supportedSectionsι A S).naturality, Functor.id_map]

/-- The isomorphism `(Γ_S P)|_W ≅ Γ_T (P|_W)` is compatible with support enlargement. -/
@[reassoc]
theorem supportedSectionsRestrictIso_hom_comp_supportedSectionsMap {S' : Closeds X}
    {T' : Closeds ((Opens.toTopCat X).obj W)}
    (hT' : (T' : Set ((Opens.toTopCat X).obj W)) = W.inclusion' ⁻¹' S') (h : S ≤ S')
    (h' : T ≤ T') :
    (W.supportedSectionsRestrictIso S T hT P).hom ≫ (supportedSectionsMap A h').app _ =
      Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
          ((supportedSectionsMap A h).app P) ≫
        (W.supportedSectionsRestrictIso S' T' hT' P).hom := by
  rw [← cancel_mono ((supportedSectionsι A T').app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P)),
    Category.assoc, Category.assoc, supportedSectionsRestrictIso_hom_comp_supportedSectionsι,
    ← NatTrans.comp_app, supportedSectionsMap_comp_supportedSectionsι,
    supportedSectionsRestrictIso_hom_comp_supportedSectionsι, ← Functor.whiskerLeft_comp,
    ← NatTrans.comp_app, supportedSectionsMap_comp_supportedSectionsι]

end Sections

section Cohomology

variable [HasProducts.{u} A] [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover ((Opens.toTopCat X).obj W)) A] (n : ℕ)
  (S : Closeds X) (T : Closeds ((Opens.toTopCat X).obj W))
  (hT : (T : Set ((Opens.toTopCat X).obj W)) = W.inclusion' ⁻¹' S) (P : (Opens X)ᵒᵖ ⥤ A)

/-- **Restriction of Čech cohomology with supports to an open subspace.** For a closed subset `S`
of `X` and its trace `T = j⁻¹ S` on the open subspace `W`, the map
`Hⁿ_S(X; P) ⟶ Hⁿ_T(W; P|_W)`: restriction to `W` of the Čech cohomology of `Γ_S P`, read through
`(Γ_S P)|_W ≅ Γ_T (P|_W)`. -/
def supportedCechCohomologyRestrict :
    ((supportedCechCohomology X A n).obj S).obj P ⟶
      ((supportedCechCohomology ((Opens.toTopCat X).obj W) A n).obj T).obj
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) :=
  W.cechCohomologyRestrict n ((supportedSections A S).obj P) ≫
    (cechCohomology ((Opens.toTopCat X).obj W) A n).map
      (W.supportedSectionsRestrictIso S T hT P).hom

theorem supportedCechCohomologyRestrict_def :
    W.supportedCechCohomologyRestrict n S T hT P =
      W.cechCohomologyRestrict n ((supportedSections A S).obj P) ≫
        (cechCohomology ((Opens.toTopCat X).obj W) A n).map
          (W.supportedSectionsRestrictIso S T hT P).hom :=
  (rfl)

/-- **Excision with supports, read on the open subspace.** If the closed subset `S` lies in `W`,
then restriction `Hⁿ_S(X; P) ⟶ Hⁿ_T(W; P|_W)` is an isomorphism, for `T = j⁻¹ S` and every
presheaf `P`. -/
theorem isIso_supportedCechCohomologyRestrict (hSW : (S : Set X) ⊆ W) :
    IsIso (W.supportedCechCohomologyRestrict n S T hT P) := by
  have := isIso_cechCohomologyRestrict_supportedSections W n hSW P
  rw [supportedCechCohomologyRestrict_def]
  exact IsIso.comp_isIso' this
    ((cechCohomology _ A n).mapIso (W.supportedSectionsRestrictIso S T hT P)).isIso_hom

/-- Restriction `Hⁿ_S(X; P) ≅ Hⁿ_T(W; P|_W)` as an isomorphism, for a closed subset `S ⊆ W` and
its trace `T = j⁻¹ S` on `W`. -/
def supportedCechCohomologyRestrictIso (hSW : (S : Set X) ⊆ W) :
    ((supportedCechCohomology X A n).obj S).obj P ≅
      ((supportedCechCohomology ((Opens.toTopCat X).obj W) A n).obj T).obj
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) :=
  have := W.isIso_supportedCechCohomologyRestrict n S T hT P hSW
  asIso (W.supportedCechCohomologyRestrict n S T hT P)

@[simp]
theorem supportedCechCohomologyRestrictIso_hom (hSW : (S : Set X) ⊆ W) :
    (W.supportedCechCohomologyRestrictIso n S T hT P hSW).hom =
      W.supportedCechCohomologyRestrict n S T hT P :=
  (rfl)

/-- **Restriction commutes with support enlargement**: for closed subsets `S ≤ S'` of `X` with
traces `T ≤ T'` on `W`, enlarging the support from `S` to `S'` and restricting agrees with
restricting and enlarging the support from `T` to `T'`. -/
@[reassoc]
theorem supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrict {S' : Closeds X}
    {T' : Closeds ((Opens.toTopCat X).obj W)}
    (hT' : (T' : Set ((Opens.toTopCat X).obj W)) = W.inclusion' ⁻¹' S') (f : S ⟶ S')
    (g : T ⟶ T') :
    ((supportedCechCohomology X A n).map f).app P ≫
        W.supportedCechCohomologyRestrict n S' T' hT' P =
      W.supportedCechCohomologyRestrict n S T hT P ≫
        ((supportedCechCohomology ((Opens.toTopCat X).obj W) A n).map g).app
          (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) := by
  -- `Hⁿ_S(X; P)` is by definition the Čech cohomology of `Γ_S P`, and its maps those of the
  -- maps of supported sections, so `key` is the statement itself
  have key : (cechCohomology X A n).map ((supportedSectionsMap A (leOfHom f)).app P) ≫
      (W.cechCohomologyRestrict n ((supportedSections A S').obj P) ≫
        (cechCohomology ((Opens.toTopCat X).obj W) A n).map
          (W.supportedSectionsRestrictIso S' T' hT' P).hom) =
      (W.cechCohomologyRestrict n ((supportedSections A S).obj P) ≫
        (cechCohomology ((Opens.toTopCat X).obj W) A n).map
          (W.supportedSectionsRestrictIso S T hT P).hom) ≫
        (cechCohomology ((Opens.toTopCat X).obj W) A n).map
          ((supportedSectionsMap A (leOfHom g)).app
            (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P)) := by
    rw [W.cechCohomologyRestrict_naturality_assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, supportedSectionsRestrictIso_hom_comp_supportedSectionsMap W S T hT P hT'
        (leOfHom f) (leOfHom g)]
  exact key

/-- **Restriction is natural in the presheaf.** -/
@[reassoc]
theorem supportedCechCohomologyRestrict_naturality {Q : (Opens X)ᵒᵖ ⥤ A} (α : P ⟶ Q) :
    ((supportedCechCohomology X A n).obj S).map α ≫ W.supportedCechCohomologyRestrict n S T hT Q =
      W.supportedCechCohomologyRestrict n S T hT P ≫
        ((supportedCechCohomology ((Opens.toTopCat X).obj W) A n).obj T).map
          (Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op α) := by
  -- `Hⁿ_S(X; P)` is by definition the Čech cohomology of `Γ_S P`, and its maps those of the
  -- maps of supported sections, so `key` is the statement itself
  have key : (cechCohomology X A n).map ((supportedSections A S).map α) ≫
      (W.cechCohomologyRestrict n ((supportedSections A S).obj Q) ≫
        (cechCohomology ((Opens.toTopCat X).obj W) A n).map
          (W.supportedSectionsRestrictIso S T hT Q).hom) =
      (W.cechCohomologyRestrict n ((supportedSections A S).obj P) ≫
        (cechCohomology ((Opens.toTopCat X).obj W) A n).map
          (W.supportedSectionsRestrictIso S T hT P).hom) ≫
        (cechCohomology ((Opens.toTopCat X).obj W) A n).map
          ((supportedSections A T).map
            (Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op α)) := by
    rw [W.cechCohomologyRestrict_naturality_assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, supportedSectionsRestrictIso_hom_naturality]
  exact key

section CompactSupports

variable [T2Space X]

/-- For compact subsets `K ⊆ K'` of `W`, enlarging the support from `K` to `K'` on `W` is
enlarging it from `j K` to `j K'` on `X`, through the restriction isomorphisms. -/
@[reassoc]
private theorem supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrictIso_inv
    {K K' : Compacts ((Opens.toTopCat X).obj W)} (h : K ⟶ K') :
    ((supportedCechCohomology ((Opens.toTopCat X).obj W) A n).map
          ((Compacts.toClosedsFunctor _).map h)).app
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) ≫
      (W.supportedCechCohomologyRestrictIso n
        (K'.map W.inclusion' (map_continuous _)).toCloseds K'.toCloseds
        (W.preimage_inclusion'_compacts_map K').symm P (W.compacts_map_inclusion'_subset K')).inv =
    (W.supportedCechCohomologyRestrictIso n
        (K.map W.inclusion' (map_continuous _)).toCloseds K.toCloseds
        (W.preimage_inclusion'_compacts_map K).symm P (W.compacts_map_inclusion'_subset K)).inv ≫
      ((supportedCechCohomology X A n).map ((Compacts.toClosedsFunctor X).map
        (homOfLE (Compacts.map_mono W.inclusion' (map_continuous _) (leOfHom h))))).app P := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (W.supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrict n _ _
    (W.preimage_inclusion'_compacts_map K).symm P (W.preimage_inclusion'_compacts_map K').symm _
    _).symm

variable [HasColimitsOfShape (Compacts X) A]
  [HasColimitsOfShape (Compacts ((Opens.toTopCat X).obj W)) A]

/-- **Extension by zero on Čech cohomology with compact supports.** The map
`Hⁿ_c(W; P|_W) ⟶ Hⁿ_c(X; P)` which on the classes supported in a compact subset `K` of `W` is the
inverse of the excision isomorphism `Hⁿ_{j K}(X; P) ≅ Hⁿ_K(W; P|_W)` followed by the structure map
of `j K`. -/
def compactSupportCechCohomologyExtend :
    (compactSupportCechCohomology ((Opens.toTopCat X).obj W) A n).obj
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) ⟶
      (compactSupportCechCohomology X A n).obj P :=
  compactSupportCechCohomologyDesc _ A n
    (fun K ↦ (W.supportedCechCohomologyRestrictIso n
        (K.map W.inclusion' (map_continuous _)).toCloseds K.toCloseds
        (W.preimage_inclusion'_compacts_map K).symm P (W.compacts_map_inclusion'_subset K)).inv ≫
      (compactSupportCechCohomologyι X A n (K.map W.inclusion' (map_continuous _))).app P)
    fun K K' h ↦ by
      rw [supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrictIso_inv_assoc,
        supportedCechCohomology_map_app_comp_compactSupportCechCohomologyι_app]

/-- On the classes supported in a compact subset `K` of `W`, extension by zero is the inverse of
the excision isomorphism `Hⁿ_{j K}(X; P) ≅ Hⁿ_K(W; P|_W)` followed by the structure map of the
compact subset `j K` of `X`. -/
@[reassoc (attr := simp)]
theorem compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtend
    (K : Compacts ((Opens.toTopCat X).obj W)) :
    (compactSupportCechCohomologyι _ A n K).app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) ≫
        W.compactSupportCechCohomologyExtend n P =
      (W.supportedCechCohomologyRestrictIso n
          (K.map W.inclusion' (map_continuous _)).toCloseds K.toCloseds
          (W.preimage_inclusion'_compacts_map K).symm P (W.compacts_map_inclusion'_subset K)).inv ≫
        (compactSupportCechCohomologyι X A n
          (K.map W.inclusion' (map_continuous _))).app P :=
  compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyDesc _ _ _ _

end CompactSupports

end Cohomology

end TopologicalSpace.Opens
