/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.FiniteFibers
public import TauCeti.Topology.Sheaves.Cech.Invariants
public import TauCeti.Topology.Sheaves.Cech.Equivariant
public import TauCeti.Topology.Sheaves.Cech.Supports.Equivariant

/-!
# Čech cohomology of a quotient by a finite group

Let a group `Γ` act on a space `X` together with a presheaf `Q`, as a functor
`E : SingleObj Γ ⥤ PresheafedSpace A`: each `g ∈ Γ` acts by a homeomorphism `g : X ⟶ X` and a
coefficient morphism `Q ⟶ g_* Q`, compatibly with composition. This is a `Γ`-equivariant presheaf
on `X`. Let `π : X ⟶ Y` be invariant, `g ≫ π = π` for every `g`, for instance the quotient map
`X ⟶ X/Γ`. Then `Γ` acts in two places:

* on the Čech cohomology `Hⁿ(X; Q)`, where `g` acts by pullback along `g⁻¹` with its coefficient
  morphism (`TauCeti.Topology.cechCohomologyAction`, from
  `TauCeti/Topology/Sheaves/Cech/Equivariant.lean`);
* on the direct image `π_* Q`, where `g` acts on the sections `Q(π⁻¹ V)` over the invariant open
  `π⁻¹ V` by the coefficient morphism of `g⁻¹` (`TauCeti.Topology.pushforwardAction`, from
  `TauCeti/Topology/Sheaves/Equivariant.lean`).

If `X` is Hausdorff, `π` is closed with finite fibres and `Q` is a sheaf, pullback along `π` is an
isomorphism `Hⁿ(Y; π_* Q) ≅ Hⁿ(X; Q)` (Pardon, Lemma A.4.8,
`TauCeti.Topology.cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers`). Pullback along any
invariant map intertwines the two actions, so this is an isomorphism of `Γ`-objects
(`TauCeti.Topology.pushforwardActionCompCechCohomologyIso`). These hypotheses hold
for the quotient map of a finite group acting on a Hausdorff space. If moreover `Γ` is finite and
its order is a unit of `k`, for a `k`-linear category of coefficients, the Čech cohomology of the
invariants `(π_* Q)^Γ` commutes with taking invariants
(`TauCeti.Topology.isIso_limit_post_cechCohomology`), and together

`Hⁿ(Y; (π_* Q)^Γ) ≅ Hⁿ(Y; π_* Q)^Γ ≅ Hⁿ(X; Q)^Γ`

(`TauCeti.Topology.cechCohomologyLimitPushforwardActionIso`). Its composite with the inclusion
of the invariants of `Hⁿ(X; Q)` is pullback along `π` of the inclusion `(π_* Q)^Γ ⟶ π_* Q`
(`TauCeti.Topology.cechCohomologyLimitPushforwardActionIso_hom_π`).

The same holds with compact supports. If `X` and `Y` are Hausdorff and `π` is proper with finite
fibres, then `Γ` acts on `Hⁿ_c(X; Q)` by pullback with compact supports
(`TauCeti.Topology.compactSupportCechCohomologyAction`, from
`TauCeti/Topology/Sheaves/Cech/Supports/Equivariant.lean`), the isomorphism
`Hⁿ_c(Y; π_* Q) ≅ Hⁿ_c(X; Q)` of Pardon's Lemma A.4.8 with compact supports
(`TauCeti.Topology.compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers`) is an
isomorphism of `Γ`-objects
(`TauCeti.Topology.pushforwardActionCompCompactSupportCechCohomologyIso`), and when `|Γ|` is a
unit of `k`

`Hⁿ_c(Y; (π_* Q)^Γ) ≅ Hⁿ_c(Y; π_* Q)^Γ ≅ Hⁿ_c(X; Q)^Γ`

(`TauCeti.Topology.compactSupportCechCohomologyLimitPushforwardActionIso`).

For a sheaf `F` on `X/Γ` and `Q = π^* F`, these are the second and third maps of Pardon's chain
of isomorphisms

`Hⁿ(X/Γ; F) ⟶ Hⁿ(X/Γ; (π_* π^* F)^Γ) ⟶ Hⁿ(X/Γ; π_* π^* F)^Γ ⟶ Hⁿ(X; π^* F)^Γ`,

and of its version with compact supports.

The canonical equivariant structure of `π^* F` and the first map are not treated here; the
statements above hold for every equivariant sheaf, such as orientation sheaves on which `Γ` acts
with a sign, which are not pulled back from the quotient.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Lemmas A.4.8 and A.4.9.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

universe u v w

namespace TauCeti.Topology

variable {A : Type v} [Category.{w} A] {Γ : Type*} [Group Γ]
  (E : SingleObj Γ ⥤ PresheafedSpace.{w, v, u} A)

section Comparison

variable [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A] {Y : TopCat.{u}}
  (π : (E.obj (SingleObj.star Γ)).carrier ⟶ Y)
  (hπ : ∀ g, (E.map g).base ≫ π = π)
  [HasColimitsOfShape (PointOpenCover (E.obj (SingleObj.star Γ)).carrier) A]
  [HasColimitsOfShape (PointOpenCover Y) A] (n : ℕ)
  [T2Space (E.obj (SingleObj.star Γ)).carrier] (hf : IsClosedMap π)
  (hfin : ∀ y, (π ⁻¹' {y}).Finite) (hQ : (E.obj (SingleObj.star Γ)).presheaf.IsSheaf)

/-- **The Čech cohomology of a direct image with its group action** (the third map of Pardon,
Lemma A.4.9). For a closed map `π` with finite fibres from a Hausdorff space, invariant under the
action `E` of `Γ` on `X` and a sheaf `Q`, the isomorphism `Hⁿ(Y; π_* Q) ≅ Hⁿ(X; Q)` of Pardon,
Lemma A.4.8, is an isomorphism of `Γ`-objects: an isomorphism of functors on `SingleObj Γ`. In
particular it identifies the invariants `Hⁿ(Y; π_* Q)^Γ ≅ Hⁿ(X; Q)^Γ` for all coefficients. -/
def pushforwardActionCompCechCohomologyIso :
    pushforwardAction E π hπ ⋙ cechCohomology Y A n ≅ cechCohomologyAction E n :=
  NatIso.ofComponents
    (fun _ ↦ cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers hf hfin n ⟨_, hQ⟩)
    fun {X Y} g ↦ by
      obtain rfl : X = SingleObj.star Γ := rfl
      obtain rfl : Y = SingleObj.star Γ := rfl
      rw [Functor.comp_map, cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers_hom]
      exact cechCohomology_map_pushforwardAction_map_comp_cechCohomologyPullback E π hπ n g

/-- The isomorphism `Hⁿ(Y; π_* Q) ≅ Hⁿ(X; Q)` of `Γ`-objects is pullback along `π`. -/
@[simp]
theorem pushforwardActionCompCechCohomologyIso_hom_app (X : SingleObj Γ) :
    (pushforwardActionCompCechCohomologyIso E π hπ n hf hfin hQ).hom.app X =
      TopCat.Hom.cechCohomologyPullback π n (𝟙 _) := by
  obtain rfl : X = SingleObj.star Γ := rfl
  rw [pushforwardActionCompCechCohomologyIso]
  exact cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers_hom hf hfin n _

section Invariants

variable {k : Type*} [CommRing k] [Linear k A] [Fintype Γ] [HasLimitsOfShape (SingleObj Γ) A]
  (hΓ : IsUnit (Fintype.card Γ : k))

/-- **Čech cohomology of a quotient by a finite group** (Pardon, Lemma A.4.9, for an equivariant
sheaf). Let a finite group `Γ`, whose order is a unit of `k`, act on a Hausdorff space `X` and a
sheaf `Q` with values in a `k`-linear category, and let `π : X ⟶ Y` be an invariant closed map with
finite fibres, such as the quotient map `X ⟶ X/Γ`. Then the Čech cohomology of the invariants
`(π_* Q)^Γ` of the direct image is the invariant part of the Čech cohomology of `Q`:
`Hⁿ(Y; (π_* Q)^Γ) ≅ Hⁿ(Y; π_* Q)^Γ ≅ Hⁿ(X; Q)^Γ`. -/
def cechCohomologyLimitPushforwardActionIso :
    (cechCohomology Y A n).obj (limit (pushforwardAction E π hπ)) ≅
      limit (cechCohomologyAction E n) :=
  have := isIso_limit_post_cechCohomology Y n hΓ (pushforwardAction E π hπ)
  asIso (limit.post _ _) ≪≫
    HasLimit.isoOfNatIso (pushforwardActionCompCechCohomologyIso E π hπ n hf hfin hQ)

/-- The isomorphism `Hⁿ(Y; (π_* Q)^Γ) ≅ Hⁿ(X; Q)^Γ`, followed by the inclusion of the invariants,
is pullback along `π` with the inclusion `(π_* Q)^Γ ⟶ π_* Q` as coefficient morphism. -/
@[reassoc (attr := simp)]
theorem cechCohomologyLimitPushforwardActionIso_hom_π (X : SingleObj Γ) :
    (cechCohomologyLimitPushforwardActionIso E π hπ n hf hfin hQ hΓ).hom ≫
        limit.π (cechCohomologyAction E n) X =
      TopCat.Hom.cechCohomologyPullback π n (limit.π (pushforwardAction E π hπ) X) := by
  obtain rfl : X = SingleObj.star Γ := rfl
  simp only [cechCohomologyLimitPushforwardActionIso, Iso.trans_hom, asIso_hom, Category.assoc,
    HasLimit.isoOfNatIso_hom_π, pushforwardActionCompCechCohomologyIso_hom_app]
  refine (Category.assoc _ _ _).symm.trans (((limit.post_π _ _ _) =≫ _).trans ?_)
  -- absorb the inclusion of the invariants into the coefficient morphism
  exact (TopCat.Hom.cechCohomology_map_comp_cechCohomologyPullback π n _ _).trans
    (congrArg (TopCat.Hom.cechCohomologyPullback π n) (Category.comp_id _))

end Invariants

section CompactSupport

variable [HasKernels A] [T2Space Y]
  [HasColimitsOfShape (Compacts (E.obj (SingleObj.star Γ)).carrier) A]
  [HasColimitsOfShape (Compacts Y) A] (hπp : IsProperMap π)

/-- **The Čech cohomology with compact supports of a direct image with its group action** (the
third map of Pardon, Lemma A.4.9, with compact supports). For a proper map `π` with finite fibres
between Hausdorff spaces, invariant under the action `E` of `Γ` on `X` and a sheaf `Q`, the
isomorphism `Hⁿ_c(Y; π_* Q) ≅ Hⁿ_c(X; Q)` of Pardon, Lemma A.4.8, is an isomorphism of
`Γ`-objects. -/
def pushforwardActionCompCompactSupportCechCohomologyIso :
    pushforwardAction E π hπ ⋙ compactSupportCechCohomology Y A n ≅
      compactSupportCechCohomologyAction E n :=
  NatIso.ofComponents
    (fun _ ↦ compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers hπp hfin n
      ⟨_, hQ⟩)
    fun {X Y} g ↦ by
      obtain rfl : X = SingleObj.star Γ := rfl
      obtain rfl : Y = SingleObj.star Γ := rfl
      rw [Functor.comp_map,
        compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers_hom]
      exact compactSupportCechCohomology_map_pushforwardAction_map_comp_pullback E π hπ n hπp g

/-- The isomorphism `Hⁿ_c(Y; π_* Q) ≅ Hⁿ_c(X; Q)` of `Γ`-objects is pullback along `π`. -/
@[simp]
theorem pushforwardActionCompCompactSupportCechCohomologyIso_hom_app (X : SingleObj Γ) :
    (pushforwardActionCompCompactSupportCechCohomologyIso E π hπ n hfin hQ hπp).hom.app X =
      TopCat.Hom.compactSupportCechCohomologyPullback π n (𝟙 _) hπp := by
  obtain rfl : X = SingleObj.star Γ := rfl
  rw [pushforwardActionCompCompactSupportCechCohomologyIso]
  exact compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers_hom hπp hfin n _

variable {k : Type*} [CommRing k] [Linear k A] [Fintype Γ] [HasLimitsOfShape (SingleObj Γ) A]
  (hΓ : IsUnit (Fintype.card Γ : k))

/-- **Čech cohomology with compact supports of a quotient by a finite group** (Pardon,
Lemma A.4.9, with compact supports, for an equivariant sheaf). Let a finite group `Γ`, whose order
is a unit of `k`, act on a Hausdorff space `X` and a sheaf `Q` with values in a `k`-linear
category, and let `π : X ⟶ Y` be an invariant proper map with finite fibres to a Hausdorff space,
such as the quotient map `X ⟶ X/Γ`. Then the Čech cohomology with compact supports of the
invariants `(π_* Q)^Γ` of the direct image is the invariant part of that of `Q`:
`Hⁿ_c(Y; (π_* Q)^Γ) ≅ Hⁿ_c(Y; π_* Q)^Γ ≅ Hⁿ_c(X; Q)^Γ`. -/
def compactSupportCechCohomologyLimitPushforwardActionIso :
    (compactSupportCechCohomology Y A n).obj (limit (pushforwardAction E π hπ)) ≅
      limit (compactSupportCechCohomologyAction E n) :=
  have := isIso_limit_post_compactSupportCechCohomology Y n hΓ (pushforwardAction E π hπ)
  asIso (limit.post _ _) ≪≫
    HasLimit.isoOfNatIso (pushforwardActionCompCompactSupportCechCohomologyIso E π hπ n hfin hQ hπp)

/-- The isomorphism `Hⁿ_c(Y; (π_* Q)^Γ) ≅ Hⁿ_c(X; Q)^Γ`, followed by the inclusion of the
invariants, is pullback with compact supports along `π` with the inclusion `(π_* Q)^Γ ⟶ π_* Q` as
coefficient morphism. -/
@[reassoc (attr := simp)]
theorem compactSupportCechCohomologyLimitPushforwardActionIso_hom_π (X : SingleObj Γ) :
    (compactSupportCechCohomologyLimitPushforwardActionIso E π hπ n hfin hQ hπp hΓ).hom ≫
        limit.π (compactSupportCechCohomologyAction E n) X =
      TopCat.Hom.compactSupportCechCohomologyPullback π n
        (limit.π (pushforwardAction E π hπ) X) hπp := by
  obtain rfl : X = SingleObj.star Γ := rfl
  simp only [compactSupportCechCohomologyLimitPushforwardActionIso, Iso.trans_hom, asIso_hom,
    Category.assoc, HasLimit.isoOfNatIso_hom_π,
    pushforwardActionCompCompactSupportCechCohomologyIso_hom_app]
  refine (Category.assoc _ _ _).symm.trans (((limit.post_π _ _ _) =≫ _).trans ?_)
  -- absorb the inclusion of the invariants into the coefficient morphism
  exact (TopCat.Hom.compactSupportCechCohomology_map_comp_compactSupportCechCohomologyPullback
    π n _ hπp _).trans (congrArg (fun c ↦ TopCat.Hom.compactSupportCechCohomologyPullback π n c hπp)
      (Category.comp_id _))

end CompactSupport

end Comparison

end TauCeti.Topology
