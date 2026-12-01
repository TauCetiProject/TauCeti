/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.Topology.Sheaves.Cech.OneVanishing

/-!
# Sheaves of values at points, and sections subject to conditions at points

Let `p : ι → X` be a family of points of a topological space `X` and `T i` a module attached to
each of them. The **sheaf of values at the points** (`TauCeti.Topology.pointValuesPresheaf`) has as
sections over an open set `U` the families `(t i)` with `t i ∈ T i`, indexed by the `i` with
`p i ∈ U`; restriction forgets the points that leave the open set. It is the product of the
skyscraper sheaves with stalk `T i` at `p i`, and it is a sheaf
(`TauCeti.Topology.isSheaf_pointValuesPresheaf`).

A morphism `g : G ⟶ pointValuesPresheaf p T` out of a sheaf `G` imposes, at each point `p i`, a
linear condition on the sections of `G` near `p i`; its kernel is the subsheaf of sections
satisfying all the conditions at the points they cover. The prototype is the normalization
sequence `0 ⟶ 𝒢 ⟶ ν_* ν^* 𝒢 ⟶ ⊕_nodes 𝒢_node` of a nodal curve, whose kernel is the sheaf of
sections on the normalization taking equal values on the two branches of every node. On a Riemann
surface, the kernel of evaluation at finitely many points is the sheaf of functions vanishing
there.

The main result computes degree one Čech cohomology of such a kernel
(`TauCeti.Topology.isZero_cechCohomology_one_kernel_of_surjective`): if `G` has no degree one Čech
cohomology and the conditions can be prescribed arbitrarily by global sections of `G`, that is
`g` is surjective on global sections, then the kernel has no degree one Čech cohomology either.
This is `TauCeti.Topology.isZero_cechCohomology_one_of_exact` applied to `0 ⟶ ker g ⟶ G ⟶ T_p`.

## Main definitions

* `TauCeti.Topology.pointValuesPresheaf`: the sheaf of values at a family of points.

## Main results

* `TauCeti.Topology.isSheaf_pointValuesPresheaf`: it is a sheaf.
* `TauCeti.Topology.isZero_cechCohomology_one_kernel_of_surjective`: the vanishing of degree one
  Čech cohomology of the kernel of a morphism to it which is surjective on global sections.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, Proc. Sympos. Pure
  Math. 62 (1997), Part 2, 45–96, proof of Lemma 10, for the normalization sequence of a nodal
  curve.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§12–16.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u} [Ring R] {ι : Type u} (p : ι → X)
  (T : ι → ModuleCat.{u} R)

/-- The **sheaf of values at the points** `p i`: its sections over `U` are the families `(t i)`,
`t i ∈ T i`, indexed by the `i` with `p i ∈ U`, and restriction to a smaller open set forgets the
points outside it. These are the sections of the product of the skyscraper sheaves with stalk
`T i` at `p i`, written as families of values rather than as a categorical product of
`skyscraperPresheaf`, so that a morphism into it is given by the values it assigns. -/
@[expose] def pointValuesPresheaf : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj U := ModuleCat.of R ((i : {i // p i ∈ U.unop}) → T i)
  map h := ModuleCat.ofHom
    { toFun := fun t i ↦ t ⟨i, h.unop.le i.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable {p T}

/-- The sections of the sheaf of values at the points over `U` are the families of values at the
points of `U`. -/
theorem pointValuesPresheaf_obj (U : (Opens X)ᵒᵖ) :
    (pointValuesPresheaf p T).obj U = ModuleCat.of R ((i : {i // p i ∈ U.unop}) → T i) :=
  (rfl)

/-- Restriction of values at the points forgets the points outside the smaller open set. -/
@[simp]
theorem pointValuesPresheaf_map_apply {U V : (Opens X)ᵒᵖ} (h : U ⟶ V)
    (t : (i : {i // p i ∈ U.unop}) → T i) (i : {i // p i ∈ V.unop}) :
    ((pointValuesPresheaf p T).map h t : (i : {i // p i ∈ V.unop}) → T i) i =
      t ⟨i, h.unop.le i.property⟩ :=
  (rfl)

/-- The zero section has value zero at every point. -/
@[simp]
theorem pointValuesPresheaf_zero_apply {U : (Opens X)ᵒᵖ} (i : {i // p i ∈ U.unop}) :
    ((0 : (pointValuesPresheaf p T).obj U) : (i : {i // p i ∈ U.unop}) → T i) i = 0 :=
  (rfl)

/-- Two sections of the sheaf of values at the points are equal when their values agree. -/
@[ext]
theorem pointValuesPresheaf_ext {U : (Opens X)ᵒᵖ} {t t' : (pointValuesPresheaf p T).obj U}
    (h : ∀ i, (t : (i : {i // p i ∈ U.unop}) → T i) i = (t' : (i : {i // p i ∈ U.unop}) → T i) i) :
    t = t' :=
  funext h

variable (p T)

/-- **The sheaf of values at the points is a sheaf.** A compatible family of sections over the
members of a family of opens glues: the value at a point `p i` of the union is read off any member
containing `p i`, and compatibility on the pairwise intersections makes it independent of the
member. -/
theorem isSheaf_pointValuesPresheaf : TopCat.Presheaf.IsSheaf (pointValuesPresheaf p T) := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun κ U sf hsf ↦ ?_
  -- the sections `sf j`, read as families of values
  let val (j : κ) : (i : {i // p i ∈ U j}) → T i := sf j
  -- the value of `sf j` at a point does not depend on the member `U j` containing it
  have hval : ∀ (i : ι) (j k : κ) (hj : p i ∈ U j) (hk : p i ∈ U k),
      val j ⟨i, hj⟩ = val k ⟨i, hk⟩ := fun i j k hj hk ↦
    congrFun (hsf j k) ⟨i, ⟨hj, hk⟩⟩
  have hmem (i : {i // p i ∈ iSup U}) : ∃ j, p i ∈ U j := Opens.mem_iSup.1 i.property
  refine ⟨(fun i ↦ val (hmem i).choose ⟨i, (hmem i).choose_spec⟩ :
    (i : {i // p i ∈ iSup U}) → T i), fun j ↦ funext fun i ↦ hval i _ _ _ _, fun s hs ↦ ?_⟩
  funext i
  exact congrFun (hs (hmem i).choose) ⟨i, (hmem i).choose_spec⟩

/-- **Degree one Čech cohomology of sections subject to conditions at points.** Let
`g : G ⟶ pointValuesPresheaf p T` impose conditions at the points `p i` on the sections of a sheaf
of modules `G`. If `G` has no degree one Čech cohomology and every family of values at the points
is the image of a global section of `G`, then the kernel of `g`, the presheaf of sections
satisfying the conditions, has no degree one Čech cohomology. -/
theorem isZero_cechCohomology_one_kernel_of_surjective {G : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R}
    (hG : TopCat.Presheaf.IsSheaf G) (g : G ⟶ pointValuesPresheaf p T)
    (h₁ : IsZero ((cechCohomology X (ModuleCat.{u} R) 1).obj G))
    (hsurj : Function.Surjective (g.app (op ⊤))) :
    IsZero ((cechCohomology X (ModuleCat.{u} R) 1).obj (kernel g)) :=
  isZero_cechCohomology_one_of_exact (ShortComplex.mk (kernel.ι g) g (kernel.condition g))
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g)) hG
    (isSheaf_pointValuesPresheaf p T) hsurj h₁

end TauCeti.Topology
