/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Inflation
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Invariants
public import TauCeti.RepresentationTheory.Smooth.Res
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.CategoryTheory.Adjunction.Mates
import TauCeti.CategoryTheory.Adjunction.Restrict
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import TauCeti.CategoryTheory.Linear.LinearFunctor
import TauCeti.RepresentationTheory.Smooth.Invariants.Exact
import TauCeti.Topology.Algebra.Group.OpenQuotient

/-!
# Inflation of smooth representations and invariants under the kernel

Let `φ : G → Q` be a continuous homomorphism of topological groups that is an open quotient map,
for instance the projection onto the quotient by a normal subgroup. Restriction along `φ` is
*inflation*: it regards a smooth representation of `Q` as a smooth representation of `G` with
trivial action of the kernel. For a smooth representation `V` of `G`, the invariants `V^{ker φ}`
are a smooth representation of `Q`, and the functor `V ↦ V^{ker φ}` is right adjoint to inflation.
Inflation is fully faithful, so the unit of the adjunction is an isomorphism.

If the kernel is compact and has invertible pro-order in the coefficient ring, then this functor is
exact, since surjections are surjective on the invariants. Averaging over the kernel gives a
projection onto the invariants. This projection is the unit of a second adjunction, with the
invariants on the left and inflation on the right.

The first adjunction is the smooth version of `Rep.resKerInvariantsAdjunction`. For a finite
kernel of invertible order, `Rep.kerAverage` and `Rep.kerInvariantsResAdjunction` are the
analogues of the averaging projection and the second adjunction. The left adjoint of inflation
along the projection `G → G ⧸ N` is the functor of
coinvariants `TauCeti.SmoothRep.quotientToCoinvariantsFunctor`.

## Main definitions

* `TauCeti.SmoothRep.kerInvariantsFunctor`: the functor `V ↦ V^{ker φ}` from smooth representations
  of `G` to smooth representations of `Q`.
* `TauCeti.SmoothRep.resKerInvariantsAdjunction`: inflation is left adjoint to it.
* `TauCeti.SmoothRep.kerInvariantsFunctorToRes`: for a homomorphism `G' → G` over `Q`, the inclusion
  of the invariants of `V` into those of the restriction of `V` to `G'`.
* `TauCeti.SmoothRep.kerAverage`: the projection onto the invariants of the kernel.
* `TauCeti.SmoothRep.kerInvariantsResAdjunction`: the invariants are left adjoint to inflation.

## Main results

* `TauCeti.SmoothRep.isIso_resKerInvariantsAdjunction_unit`: the unit is an isomorphism.
* `TauCeti.SmoothRep.isIso_kerInvariantsFunctorToRes`: the inclusion `kerInvariantsFunctorToRes` is
  an isomorphism if the kernel of `G' → Q` maps onto the kernel of `G → Q`.
* `TauCeti.SmoothRep.kerInvariantsFunctorToRes_id_app`,
  `TauCeti.SmoothRep.kerInvariantsFunctorToRes_comp_app`: these inclusions are compatible with
  identities and composites of homomorphisms over `Q`.
* `TauCeti.SmoothRep.preservesFiniteColimits_kerInvariantsFunctor`: exactness for a compact kernel
  of invertible pro-order.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, p. 11, and §3.3, Proposition 10(2), p. 17, for averaging and
  the exactness of invariants.
-/

public section

open CategoryTheory CategoryTheory.Limits Representation

namespace TauCeti.SmoothRep

universe w u v v' v''

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  {Q : Type v'} [Group Q] [TopologicalSpace Q] (φ : G →ₜ* Q) (hφ : IsOpenQuotientMap φ)

/-- The invariants of a smooth representation of `G` under the kernel of an open quotient map
`φ : G → Q` are a smooth representation of `Q`. -/
theorem isSmooth_kerInvariants (V : SmoothRep.{w} A G) :
    IsSmooth (Rep.kerInvariants (φ : G →* Q) hφ.surjective V.obj).ρ where
  isOpen_stabilizer v := by
    -- The preimage in `G` of the stabilizer of `v` is the stabilizer in `G` of the vector `v`.
    rw [← hφ.isQuotientMap.isOpen_preimage]
    convert IsSmooth.isOpen_stabilizer (ρ := V.obj.ρ) (v : V.obj) using 1
    ext g
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_stabilizer]
    rw [Subtype.ext_iff]
    exact Eq.congr_left (Rep.coe_kerInvariants_ρ_apply (φ : G →* Q) hφ.surjective V.obj g v)

/-- **Invariants under the kernel as a functor of smooth representations.** For an open quotient map
`φ : G → Q`, the functor sends a smooth representation `V` of `G` to the smooth representation
`V^{ker φ}` of `Q`, on which `φ g` acts as `g`. It lifts `Rep.kerInvariantsFunctor`. -/
-- The definition is exposed because a vector of `(kerInvariantsFunctor A φ hφ).obj V` has the type
-- of an invariant vector of `V` only after unfolding.
@[expose] noncomputable def kerInvariantsFunctor : SmoothRep.{w} A G ⥤ SmoothRep.{w} A Q :=
  ObjectProperty.lift _ (ι A G ⋙ Rep.kerInvariantsFunctor A (φ : G →* Q) hφ.surjective)
    (isSmooth_kerInvariants A φ hφ)

/-- The representation underlying the invariants of `V` is `Rep.kerInvariants`. -/
@[simp]
theorem kerInvariantsFunctor_obj_obj (V : SmoothRep.{w} A G) :
    ((kerInvariantsFunctor A φ hφ).obj V).obj =
      Rep.kerInvariants (φ : G →* Q) hφ.surjective V.obj :=
  (rfl)

/-- Taking invariants of smooth representations and then forgetting smoothness is taking invariants
in `Rep`. -/
theorem kerInvariantsFunctor_comp_ι :
    kerInvariantsFunctor.{w} A φ hφ ⋙ ι A Q =
      ι A G ⋙ Rep.kerInvariantsFunctor A (φ : G →* Q) hφ.surjective :=
  (rfl)

/-- On invariant vectors, the functor of invariants applies the underlying map of `f`. -/
@[simp]
theorem coe_kerInvariantsFunctor_map_hom_hom_apply {V W : SmoothRep.{w} A G} (f : V ⟶ W)
    (v : invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype)) :
    Subtype.val (((kerInvariantsFunctor A φ hφ).map f).hom.hom v) = f.hom.hom v :=
  (rfl)

/-- Taking invariants of smooth representations is additive. -/
instance additive_kerInvariantsFunctor : (kerInvariantsFunctor.{w} A φ hφ).Additive :=
  have : (kerInvariantsFunctor.{w} A φ hφ ⋙ ι A Q).Additive := by
    rw [kerInvariantsFunctor_comp_ι]
    infer_instance
  Functor.additive_of_comp_faithful _ (ι A Q)

/-- Taking invariants of smooth representations is `A`-linear. -/
instance linear_kerInvariantsFunctor : (kerInvariantsFunctor.{w} A φ hφ).Linear A :=
  have : (kerInvariantsFunctor.{w} A φ hφ ⋙ ι A Q).Linear A := by
    rw [kerInvariantsFunctor_comp_ι]
    infer_instance
  Functor.linear_of_comp_faithful A _ (ι A Q)

/-- **Inflation of smooth representations is left adjoint to invariants under the kernel.** This is
the adjunction `Rep.resKerInvariantsAdjunction` for all representations, restricted to the smooth
ones. -/
noncomputable def resKerInvariantsAdjunction :
    resFunctor.{w} A φ ⊣ kerInvariantsFunctor A φ hφ :=
  -- By definition both functors are the lifts of the ambient functors that `fullSubcategory` needs.
  (Rep.resKerInvariantsAdjunction A (φ : G →* Q) hφ.surjective).fullSubcategory _ _

/-- The unit of the adjunction views `m : M` as an invariant vector of the inflation of `M`. -/
theorem coe_resKerInvariantsAdjunction_unit_app_hom_hom_apply (M : SmoothRep.{w} A Q) (m : M.obj) :
    Subtype.val (((resKerInvariantsAdjunction A φ hφ).unit.app M).hom.hom m) = m := by
  have h : ((resKerInvariantsAdjunction A φ hφ).unit.app M).hom =
      (Rep.resKerInvariantsAdjunction A (φ : G →* Q) hφ.surjective).unit.app M.obj := by
    rw [resKerInvariantsAdjunction]
    exact Adjunction.fullSubcategory_unit_app_hom _ _ _ M
  exact (congrArg (fun f ↦ Subtype.val (f.hom m)) h).trans
    (Rep.coe_resKerInvariantsAdjunction_unit_app_hom_apply (φ : G →* Q) hφ.surjective M.obj m)

/-- Under the adjunction, a `G`-map `f : M → V` from an inflated representation corresponds to the
map `M → V^{ker φ}` with the same values. -/
@[simp]
theorem coe_resKerInvariantsAdjunction_homEquiv_apply_hom_hom_apply {M : SmoothRep.{w} A Q}
    {V : SmoothRep.{w} A G} (f : (resFunctor A φ).obj M ⟶ V) (m : M.obj) :
    Subtype.val (((resKerInvariantsAdjunction A φ hφ).homEquiv M V f).hom.hom m) = f.hom.hom m := by
  rw [Adjunction.homEquiv_unit]
  exact (coe_kerInvariantsFunctor_map_hom_hom_apply A φ hφ f _).trans
    (congrArg f.hom.hom (coe_resKerInvariantsAdjunction_unit_app_hom_hom_apply A φ hφ M m))

/-- Under the adjunction, a `Q`-map `f : M → V^{ker φ}` corresponds to the `G`-map `M → V` with the
same values. -/
@[simp↓]
theorem resKerInvariantsAdjunction_homEquiv_symm_apply_hom_hom_apply {M : SmoothRep.{w} A Q}
    {V : SmoothRep.{w} A G} (f : M ⟶ (kerInvariantsFunctor A φ hφ).obj V) (m : M.obj) :
    (((resKerInvariantsAdjunction A φ hφ).homEquiv M V).symm f).hom.hom m =
      Subtype.val (f.hom.hom m) :=
  (coe_resKerInvariantsAdjunction_homEquiv_apply_hom_hom_apply A φ hφ _ m).symm.trans
    congr(Subtype.val (($(Equiv.apply_symm_apply _ f)).hom.hom m))

/-- The counit of the adjunction is the inclusion `V^{ker φ} → V`. -/
theorem resKerInvariantsAdjunction_counit_app_hom_hom_apply (V : SmoothRep.{w} A G)
    (v : invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype)) :
    ((resKerInvariantsAdjunction A φ hφ).counit.app V).hom.hom v = (v : V.obj) := by
  have h : ((resKerInvariantsAdjunction A φ hφ).counit.app V).hom =
      (Rep.resKerInvariantsAdjunction A (φ : G →* Q) hφ.surjective).counit.app V.obj := by
    rw [resKerInvariantsAdjunction]
    exact Adjunction.fullSubcategory_counit_app_hom _ _ _ V
  exact (congrArg (fun f ↦ f.hom v) h).trans
    (Rep.resKerInvariantsAdjunction_counit_app_hom_apply (φ : G →* Q) hφ.surjective V.obj v)

/-- The unit of the adjunction is an isomorphism, since the kernel acts trivially on an inflated
representation. -/
instance isIso_resKerInvariantsAdjunction_unit :
    IsIso (resKerInvariantsAdjunction.{w} A φ hφ).unit :=
  have := full_resFunctor.{w} (A := A) φ hφ.surjective
  inferInstance

/-- Taking invariants of smooth representations under the kernel of `φ` preserves limits. -/
instance preservesLimits_kerInvariantsFunctor :
    PreservesLimits (kerInvariantsFunctor.{w} A φ hφ) :=
  (resKerInvariantsAdjunction A φ hφ).rightAdjoint_preservesLimits

/-! ### Changing the group -/

section Res

variable {G' : Type v''} [Group G'] [TopologicalSpace G'] {φ' : G' →ₜ* Q}
  (hφ' : IsOpenQuotientMap φ') (i : G' →ₜ* G)

/-- For a homomorphism `i : G' → G` over `Q`, the inclusion of the invariants `V^{ker φ}` of a
smooth representation `V` of `G` into the invariants of the restriction of `V` to `G'` under the
kernel of `G' → Q`, as a natural transformation of functors to smooth representations of `Q`. It is
the mate, under the adjunctions `resKerInvariantsAdjunction`, of the comparison of the inflation
from `Q` to `G'` with the inflation to `G` followed by the restriction to `G'`. -/
noncomputable def kerInvariantsFunctorToRes (h : φ.comp i = φ') :
    kerInvariantsFunctor.{w} A φ hφ ⟶ resFunctor A i ⋙ kerInvariantsFunctor A φ' hφ' :=
  (Functor.rightUnitor _).inv ≫
    mateEquiv (G := 𝟭 _) (H := resFunctor A i) (resKerInvariantsAdjunction A φ hφ)
      (resKerInvariantsAdjunction A φ' hφ')
      ((Functor.leftUnitor _).hom ≫ (resFunctorCompIso A φ i ≪≫ resFunctorCongr A h).inv)

/-- The map `kerInvariantsFunctorToRes` does not change vectors. -/
@[simp↓]
theorem coe_kerInvariantsFunctorToRes_app_hom_hom_apply (h : φ.comp i = φ') (V : SmoothRep.{w} A G)
    (v : invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype)) :
    Subtype.val (p := (· ∈ invariants
        (((resFunctor A i).obj V).obj.ρ.comp (φ' : G' →* Q).ker.subtype)))
      (((kerInvariantsFunctorToRes A φ hφ hφ' i h).app V).hom.hom v) = (v : V.obj) := by
  let α : TwoSquare (𝟭 _) (resFunctor.{w} A φ) (resFunctor A φ') (resFunctor A i) :=
    (Functor.leftUnitor _).hom ≫ (resFunctorCompIso A φ i ≪≫ resFunctorCongr A h).inv
  have ht : (kerInvariantsFunctorToRes A φ hφ hφ' i h).app V =
      (mateEquiv (resKerInvariantsAdjunction A φ hφ)
        (resKerInvariantsAdjunction A φ' hφ') α).app V := by
    rw [kerInvariantsFunctorToRes, NatTrans.comp_app, Functor.rightUnitor_inv_app]
    exact Category.id_comp _
  let W := (kerInvariantsFunctor A φ hφ).obj V
  have hα : α.app W = (resFunctorCongr A h).inv.app W ≫ (resFunctorCompIso A φ i).inv.app W := by
    simp only [α, NatTrans.comp_app, Functor.leftUnitor_hom_app, Iso.trans_inv]
    exact Category.id_comp _
  -- The left side is a value of the counit for `φ'`, which `mateEquiv_counit` computes.
  have hm := mateEquiv_counit (resKerInvariantsAdjunction A φ hφ)
    (resKerInvariantsAdjunction A φ' hφ') α V
  rw [← ht, hα] at hm
  replace hm := ((resKerInvariantsAdjunction A φ' hφ').homEquiv_counit _ _ _).trans hm
  -- `rw` cannot use the lemmas on values: `resFunctor` and `kerInvariantsFunctor` in the types of
  -- the vectors block it.
  refine (resKerInvariantsAdjunction_homEquiv_symm_apply_hom_hom_apply A φ' hφ'
    (M := (kerInvariantsFunctor A φ hφ).obj V) (V := (resFunctor A i).obj V)
      ((kerInvariantsFunctorToRes A φ hφ hφ' i h).app V) v).symm.trans
        (congr(($hm).hom.hom v).trans ((comp_hom_hom_apply _ _ _).trans ?_))
  refine (resFunctor_map_hom_hom_apply i ((resKerInvariantsAdjunction A φ hφ).counit.app V)
    _).trans ?_
  refine (congrArg ((resKerInvariantsAdjunction A φ hφ).counit.app V).hom.hom ?_).trans
    (resKerInvariantsAdjunction_counit_app_hom_hom_apply A φ hφ V v)
  exact (comp_hom_hom_apply _ _ _).trans <|
    (resFunctorCompIso_inv_app_hom_hom_apply A φ i W _).trans
      (resFunctorCongr_inv_app_hom_hom_apply A h W v)

/-- The map `kerInvariantsFunctorToRes` is injective. -/
theorem kerInvariantsFunctorToRes_app_hom_hom_injective (h : φ.comp i = φ')
    (V : SmoothRep.{w} A G) :
    Function.Injective ((kerInvariantsFunctorToRes A φ hφ hφ' i h).app V).hom.hom :=
  fun v w hvw ↦ Subtype.ext <|
    (coe_kerInvariantsFunctorToRes_app_hom_hom_apply A φ hφ hφ' i h V v).symm.trans <|
      (congrArg _ hvw).trans (coe_kerInvariantsFunctorToRes_app_hom_hom_apply A φ hφ hφ' i h V w)

instance mono_kerInvariantsFunctorToRes_app (h : φ.comp i = φ') (V : SmoothRep.{w} A G) :
    Mono ((kerInvariantsFunctorToRes A φ hφ hφ' i h).app V) :=
  (mono_iff_injective _).2 (kerInvariantsFunctorToRes_app_hom_hom_injective A φ hφ hφ' i h V)

/-- For the identity of `G`, the map `kerInvariantsFunctorToRes` is the identity, up to the
isomorphism of the restriction along the identity with the identity functor. -/
-- The `_assoc` form is not a simp lemma: `simp` already proves it, so the simpNF linter rejects it.
@[reassoc, simp]
theorem kerInvariantsFunctorToRes_id_app (V : SmoothRep.{w} A G) :
    (kerInvariantsFunctorToRes A φ hφ hφ (.id G) (ContinuousMonoidHom.ext fun _ ↦ rfl)).app V ≫
      (kerInvariantsFunctor A φ hφ).map ((resFunctorIdIso A G).hom.app V) = 𝟙 _ :=
  -- `rw` cannot use `comp_hom_hom_apply` here: the functor objects in the types block it.
  hom_ext_apply fun v ↦ (comp_hom_hom_apply _ _ v).trans <| Subtype.ext <|
    (coe_kerInvariantsFunctor_map_hom_hom_apply A φ hφ _ _).trans <|
      (resFunctorIdIso_hom_app_hom_hom_apply A V _).trans <|
        (coe_kerInvariantsFunctorToRes_app_hom_hom_apply A φ hφ hφ (.id G) _ V v).trans
          (congrArg Subtype.val (id_hom_hom_apply _ v)).symm

/-- For homomorphisms `i' : G'' → G'` and `i : G' → G` over `Q`, the composite of the maps
`kerInvariantsFunctorToRes` for `i` and for `i'` is the map for `i ∘ i'`, up to the isomorphism of
the restriction in two steps with the restriction along the composite. -/
@[reassoc (attr := simp)]
theorem kerInvariantsFunctorToRes_comp_app {G'' : Type*} [Group G''] [TopologicalSpace G'']
    {φ'' : G'' →ₜ* Q} (hφ'' : IsOpenQuotientMap φ'') (i' : G'' →ₜ* G') (h : φ.comp i = φ')
    (h' : φ'.comp i' = φ'') (V : SmoothRep.{w} A G) :
    (kerInvariantsFunctorToRes A φ hφ hφ' i h).app V ≫
        (kerInvariantsFunctorToRes A φ' hφ' hφ'' i' h').app ((resFunctor A i).obj V) =
      (kerInvariantsFunctorToRes A φ hφ hφ'' (i.comp i') (h' ▸ h ▸ rfl)).app V ≫
        (kerInvariantsFunctor A φ'' hφ'').map ((resFunctorCompIso A i i').inv.app V) := by
  refine hom_ext_apply fun v ↦ ?_
  rw [comp_hom_hom_apply, comp_hom_hom_apply]
  refine Subtype.ext ?_
  -- Both sides are the vector `v` of `V`. The lemmas on values are composed as terms because the
  -- composite `resFunctor A i ⋙ kerInvariantsFunctor A φ' hφ'` in the types blocks `rw`.
  refine (coe_kerInvariantsFunctorToRes_app_hom_hom_apply A φ' hφ' hφ'' i' h'
    ((resFunctor A i).obj V) _).trans <|
      (coe_kerInvariantsFunctorToRes_app_hom_hom_apply A φ hφ hφ' i h V v).trans ?_
  refine ((coe_kerInvariantsFunctor_map_hom_hom_apply A φ'' hφ'' _ _).trans <|
    (resFunctorCompIso_inv_app_hom_hom_apply A i i' V _).trans ?_).symm
  exact coe_kerInvariantsFunctorToRes_app_hom_hom_apply A φ hφ hφ'' (i.comp i') _ V v

/-- If the kernel of `G' → Q` maps onto the kernel of `G → Q`, then the invariants of a smooth
representation of `G` under the kernel of `G → Q` can be computed after restriction to `G'`. -/
theorem isIso_kerInvariantsFunctorToRes (h : φ.comp i = φ')
    (hker : (φ : G →* Q).ker ≤ (φ' : G' →* Q).ker.map (i : G' →* G)) :
    IsIso (kerInvariantsFunctorToRes.{w} A φ hφ hφ' i h) := by
  have (V : SmoothRep.{w} A G) : IsIso ((kerInvariantsFunctorToRes A φ hφ hφ' i h).app V) := by
    refine (isIso_iff_of_reflects_iso _ (ι A Q)).1 <| (ConcreteCategory.isIso_iff_bijective _).2
      ⟨kerInvariantsFunctorToRes_app_hom_hom_injective A φ hφ hφ' i h V, fun v ↦
        ⟨⟨v.val, (mem_invariants _ _).2 fun u ↦ ?_⟩, Subtype.ext
          (coe_kerInvariantsFunctorToRes_app_hom_hom_apply A φ hφ hφ' i h V _)⟩⟩
    obtain ⟨k, hk, hku⟩ := hker u.property
    exact congr(V.obj.ρ $hku.symm v.val).trans <|
      congr($(resFunctor_obj_obj_ρ_apply i V k) v.val).symm.trans
        ((mem_invariants _ _).1 v.property ⟨k, hk⟩)
  exact NatIso.isIso_of_isIso_app _

end Res

variable {A φ}

/-- **Invariants under the kernel are exact** if the kernel of `φ` is compact and has invertible
pro-order in `A`: the functor `V ↦ V^{ker φ}` preserves finite colimits. It preserves finite limits
without a condition on the kernel. -/
theorem preservesFiniteColimits_kerInvariantsFunctor [SeparatelyContinuousMul G]
    [CompactSpace (φ : G →* Q).ker]
    (hU : HasUnitProOrder A (φ : G →* Q).ker) :
    PreservesFiniteColimits (kerInvariantsFunctor.{w} A φ hφ) := by
  have : SeparatelyContinuousMul Q := hφ.isQuotientMap.separatelyContinuousMul
  have : (kerInvariantsFunctor.{w} A φ hφ).PreservesEpimorphisms :=
    ⟨fun f _ ↦ (epi_iff_surjective _).2
      (invariantsFunctor_map_surjective (φ : G →* Q).ker hU f ((epi_iff_surjective f).1 ‹_›))⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (kerInvariantsFunctor.{w} A φ hφ)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

variable [SeparatelyContinuousMul G] [CompactSpace (φ : G →* Q).ker]
  (hU : HasUnitProOrder A (φ : G →* Q).ker)

/-- **The averaging projection onto the invariants of the kernel**, as a morphism from a smooth
representation `V` of `G` to the inflation of `V^{ker φ}`. -/
noncomputable def kerAverage (V : SmoothRep.{w} A G) :
    V ⟶ (resFunctor A φ).obj ((kerInvariantsFunctor A φ hφ).obj V) :=
  have p := isProj_smoothAverage (V.obj.ρ.comp (φ : G →* Q).ker.subtype) hU
  ObjectProperty.homMk <| Rep.ofHom
    ⟨p.codRestrict, fun g ↦ by
      refine LinearMap.ext fun v ↦ Subtype.ext ?_
      exact (smoothAverage_apply_comm_of_normal V.obj.ρ _ hU g v).trans
        (Rep.coe_kerInvariants_ρ_apply (φ : G →* Q) hφ.surjective V.obj g (p.codRestrict v)).symm⟩

/-- The averaging projection applies the averaging operator of the kernel. It is not a `simp` lemma,
since `simp` rewrites the functor objects in the type of its left-hand side. -/
theorem coe_kerAverage_hom_hom_apply (V : SmoothRep.{w} A G) (v : V.obj) :
    Subtype.val (p := (· ∈ invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype)))
        ((kerAverage hφ hU V).hom.hom v) =
      smoothAverage (V.obj.ρ.comp (φ : G →* Q).ker.subtype) hU v :=
  (rfl)

/-- The averaging projection fixes the invariant vectors. It is not a `simp` lemma, for the same
reason as `coe_kerAverage_hom_hom_apply`. -/
theorem kerAverage_hom_hom_apply_coe (V : SmoothRep.{w} A G)
    (v : invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype)) :
    (kerAverage hφ hU V).hom.hom (v : V.obj) = v :=
  (isProj_smoothAverage (V.obj.ρ.comp (φ : G →* Q).ker.subtype) hU).codRestrict_apply_cod v

/-- **Invariants under a compact kernel of invertible pro-order are left adjoint to inflation.** The
unit is the averaging projection `kerAverage`. For an arbitrary kernel the invariants are right
adjoint to inflation, by `resKerInvariantsAdjunction`. -/
noncomputable def kerInvariantsResAdjunction :
    kerInvariantsFunctor.{w} A φ hφ ⊣ resFunctor A φ :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := kerAverage hφ hU
          naturality V W f := by
            ext v
            have h := (f.hom.hom.res (φ : G →* Q).ker.subtype).map_smoothAverage _ hU v
            rw [IntertwiningMap.coe_res] at h
            let hf := (kerInvariantsFunctor A φ hφ).map f
            have he := congrArg (fun g ↦ g.hom ((kerAverage hφ hU V).hom.hom v))
              (resFunctor_map_hom φ hf)
            have hr := he.trans (Rep.resMap_hom_apply (φ : G →* Q) hf.hom
              ((kerAverage hφ hU V).hom.hom v))
            -- Extensionality inserts toLinearMap, so rewriting misses the pointwise composite.
            change (kerAverage hφ hU W).hom.hom (f.hom.hom v) =
              ((resFunctor A φ).map hf).hom.hom ((kerAverage hφ hU V).hom.hom v)
            apply Subtype.ext
            exact (coe_kerAverage_hom_hom_apply hφ hU W (f.hom.hom v)).trans <|
              h.symm.trans <|
                (congrArg f.hom.hom (coe_kerAverage_hom_hom_apply hφ hU V v).symm).trans
                  ((coe_kerInvariantsFunctor_map_hom_hom_apply A φ hφ f _).symm.trans
                    (congrArg Subtype.val hr.symm)) }
      counit := inv (resKerInvariantsAdjunction A φ hφ).unit
      left_triangle := by
        ext1; ext1 V
        have h : (kerInvariantsFunctor A φ hφ).map (kerAverage hφ hU V) =
            (resKerInvariantsAdjunction A φ hφ).unit.app ((kerInvariantsFunctor A φ hφ).obj V) := by
          ext v
          exact Subtype.ext <|
            (coe_kerInvariantsFunctor_map_hom_hom_apply A φ hφ (kerAverage hφ hU V) v).trans <|
              (kerAverage_hom_hom_apply_coe hφ hU V v).trans
                (coe_resKerInvariantsAdjunction_unit_app_hom_hom_apply A φ hφ _ v).symm
        simp [h]
      right_triangle := by
        ext1; ext1 M
        have h : kerAverage hφ hU ((resFunctor A φ).obj M) =
            (resFunctor A φ).map ((resKerInvariantsAdjunction A φ hφ).unit.app M) := by
          ext m
          have hm := coe_resKerInvariantsAdjunction_unit_app_hom_hom_apply A φ hφ M m
          have := kerAverage_hom_hom_apply_coe hφ hU ((resFunctor A φ).obj M)
            (((resKerInvariantsAdjunction A φ hφ).unit.app M).hom.hom m)
          rw [hm] at this
          have he := congrArg (fun g ↦ g.hom m)
            (resFunctor_map_hom φ ((resKerInvariantsAdjunction A φ hφ).unit.app M))
          have hr := he.trans (Rep.resMap_hom_apply (φ : G →* Q)
            ((resKerInvariantsAdjunction A φ hφ).unit.app M).hom m)
          exact this.trans hr.symm
        simp [h] }

/-- The unit of the adjunction is the averaging projection. -/
@[simp]
theorem kerInvariantsResAdjunction_unit_app (V : SmoothRep.{w} A G) :
    (kerInvariantsResAdjunction hφ hU).unit.app V = kerAverage hφ hU V :=
  (rfl)

/-- The counit of the adjunction is the inverse of the unit of the adjunction between inflation and
invariants. -/
theorem kerInvariantsResAdjunction_counit :
    (kerInvariantsResAdjunction.{w} hφ hU).counit =
      inv (resKerInvariantsAdjunction A φ hφ).unit :=
  (rfl)

/-- The counit sends a kernel-invariant vector of the inflation of `M` to its value in `M`.
This is not a `simp` lemma because `simp` rewrites the composite and identity functor objects
in the type of the left-hand side. -/
theorem kerInvariantsResAdjunction_counit_app_hom_hom_apply (M : SmoothRep.{w} A Q)
    (v : invariants (((resFunctor A φ).obj M).obj.ρ.comp (φ : G →* Q).ker.subtype)) :
    ((kerInvariantsResAdjunction hφ hU).counit.app M).hom.hom v = v.val := by
  let η := (resKerInvariantsAdjunction A φ hφ).unit
  have hv : (η.app M).hom.hom v.val = v :=
    Subtype.ext (coe_resKerInvariantsAdjunction_unit_app_hom_hom_apply A φ hφ M _)
  rw [kerInvariantsResAdjunction_counit]
  exact ((ι A Q).map_inv_apply_eq_iff ((asIso η).app M)).2 hv

/-- The inverse hom-set equivalence restricts a map `V → M` to the invariant vectors of `V`. -/
@[simp]
theorem kerInvariantsResAdjunction_homEquiv_symm_apply_hom_hom_apply
    {V : SmoothRep.{w} A G} {M : SmoothRep.{w} A Q} (f : V ⟶ (resFunctor A φ).obj M)
    (v : invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype)) :
    (((kerInvariantsResAdjunction hφ hU).homEquiv V M).symm f).hom.hom v = f.hom.hom v := by
  rw [Adjunction.homEquiv_counit]
  exact (kerInvariantsResAdjunction_counit_app_hom_hom_apply hφ hU M _).trans
    (coe_kerInvariantsFunctor_map_hom_hom_apply A φ hφ f v)

end TauCeti.SmoothRep
