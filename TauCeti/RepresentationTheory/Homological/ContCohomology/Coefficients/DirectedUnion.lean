/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.TorsionBy
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FilteredColimits
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Subquotients

/-!
# Continuous cohomology of a directed union of subrepresentations

Let `G` be a compact group, `X` a smooth discrete representation of `G` over a topological ring
`R`, and `F : ι →o Subrepresentation X` a monotone family of subrepresentations indexed by a
directed order, whose union is `X`. Continuous cohomology commutes with this union, in every
degree:

```text
Hⁿ(G, X) = colim_i Hⁿ(G, F i),
```

the colimit taken along the coefficient maps of the inclusions. Thus every class of `Hⁿ(G, X)`
comes from some `F i`, and a class of `Hⁿ(G, F i)` that vanishes in `Hⁿ(G, X)` already vanishes in
`Hⁿ(G, F j)` for some `j ≥ i`. The diagram of the `F i` is a filtered colimit on underlying sets,
so the statement is an instance of the commutation of `Hⁿ(G, -)` with filtered colimits of smooth
discrete coefficients (`TauCeti.ContinuousCohomology.isColimitMapCoconeOfIsColimitForget`).

Two families are used. The finitely generated subrepresentations of `X`
(`TauCeti.SmoothDiscreteTopRep.fgSubrepresentationDiagram`) exhaust every smooth discrete `X`; the
`aⁿ`-torsion subrepresentations `X[aⁿ]` (`TauCeti.SmoothDiscreteTopRep.powTorsionBy`) form an
increasing chain indexed by `ℕ`, which exhausts `X` when `X` is `a`-primary torsion, such as
`V/T` for a lattice `T` in a `p`-adic representation `V` and `a = p`.

Each `F i` is made a representation through Tau Ceti's `TopRep.subrepresentation`, with the
subspace topology.

## Main definitions

* `TauCeti.SmoothDiscreteTopRep.subrepresentationDiagram`: the subrepresentations `F i` as a
  diagram of smooth discrete representations indexed by `ι`.
* `TauCeti.SmoothDiscreteTopRep.subrepresentationCocone`: the cocone of their inclusions into `X`.
* `TauCeti.SmoothDiscreteTopRep.powTorsionBy`: the chain of `aⁿ`-torsion subrepresentations.

## Main results

* `TauCeti.SmoothDiscreteTopRep.isColimitForgetSubrepresentationCocone`: for a directed family
  covering `X`, the cocone is a colimit on underlying sets.
* `TauCeti.SmoothDiscreteTopRep.isColimitContinuousCohomologySubrepresentationCocone`:
  `Hⁿ(G, X)` is the colimit of the `Hⁿ(G, F i)`.
* `TauCeti.SmoothDiscreteTopRep.exists_coeffMap_subrepresentationCocone_eq` and
  `TauCeti.SmoothDiscreteTopRep.exists_coeffMap_subrepresentationDiagram_map_eq_zero`: the two
  elementwise halves of the colimit statement.
* `TauCeti.SmoothDiscreteTopRep.isColimitContinuousCohomologyPowTorsionBy`: for an `a`-primary
  torsion `X`, `Hⁿ(G, X) = colim_k Hⁿ(G, X[aᵏ])`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.5.1).
* J.-P. Serre, *Galois Cohomology*, Ch. I, §2.2, Proposition 8.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w' w v u

namespace TauCeti.SmoothDiscreteTopRep

open _root_.ContinuousCohomology TauCeti.ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### The diagram of a monotone family of subrepresentations -/

section Diagram

variable {R : Type v} [Ring R] [TopologicalSpace R] (X : SmoothDiscreteTopRep.{v, u, w} R G)
  {ι : Type w'} [Preorder ι]
  (F : ι →o Subrepresentation X.obj.ρ.toRepresentation)

/-- A monotone family `F` of subrepresentations of a smooth discrete representation `X`, as a
diagram of smooth discrete representations: `i` goes to the representation on the underlying
submodule of `F i`, with the subspace topology, and `i ≤ j` goes to the induced inclusion. The body
is exposed so that the object at `i` is, definitionally, the representation
`TopRep.subrepresentation` on `(F i).toSubmodule`, which is what statements about its cohomology
are written against. -/
@[expose] noncomputable def subrepresentationDiagram : ι ⥤ SmoothDiscreteTopRep.{v, u, w} R G where
  obj i := ⟨TopRep.subrepresentation X.obj (F i).toSubmodule
      (F i).contRepresentation_apply_mem_toSubmodule, X.property.subrepresentation _ _⟩
  map {i j} f := ObjectProperty.homMk <|
    TopRep.subrepresentationLift X.obj (F j).toSubmodule
      (F j).contRepresentation_apply_mem_toSubmodule
      (TopRep.subrepresentationι X.obj (F i).toSubmodule
          (F i).contRepresentation_apply_mem_toSubmodule)
      fun y ↦ (congrArg (· ∈ (F j).toSubmodule) (TopRep.subrepresentationι_apply _ _ _ y)).mpr
        (F.monotone (leOfHom f) y.property)
  map_id i := ObjectProperty.hom_ext _ <| by
    rw [ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.id_hom]
    exact (TopRep.subrepresentationLift_unique _ _ _ _ _ _ (Category.id_comp _)).symm
  map_comp f g := ObjectProperty.hom_ext _ <| by
    rw [ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.homMk_hom, ObjectProperty.homMk_hom]
    exact (TopRep.subrepresentationLift_unique _ _ _ _ _ _ (by simp)).symm

/-- The cocone of the inclusions of the subrepresentations `F i` into `X`. The body is exposed so
that its point is, definitionally, `X` itself. -/
@[expose] noncomputable def subrepresentationCocone : Cocone (subrepresentationDiagram X F) where
  pt := X
  ι :=
    { app i := ObjectProperty.homMk <|
        TopRep.subrepresentationι X.obj (F i).toSubmodule
            (F i).contRepresentation_apply_mem_toSubmodule
      naturality _ _ _ := ObjectProperty.hom_ext _ <|
        (TopRep.subrepresentationLift_comp_ι _ _ _ _ _).trans (Category.comp_id _).symm }

/-- The object of `subrepresentationDiagram` at `i` is the representation on `F i`. -/
@[simp]
theorem subrepresentationDiagram_obj_obj (i : ι) :
    ((subrepresentationDiagram X F).obj i).obj = TopRep.subrepresentation X.obj (F i).toSubmodule
      (F i).contRepresentation_apply_mem_toSubmodule :=
  (rfl)

-- Not `@[simp]`: the codomain of the leg is written through `Functor.const`, which
-- `Functor.const_obj_obj` rewrites first, so the left-hand side is not in simp normal form.
/-- The leg of `subrepresentationCocone` at `i` is the inclusion of the subrepresentation. -/
theorem subrepresentationCocone_ι_app_hom_apply (i : ι)
    (y : ((subrepresentationDiagram X F).obj i).obj.V) :
    ((subrepresentationCocone X F).ι.app i).hom.hom y = y.val :=
  TopRep.subrepresentationι_apply _ _ _ y

/-- The transition map of `subrepresentationDiagram` along `i ≤ j` is the inclusion. -/
@[simp]
theorem coe_subrepresentationDiagram_map_hom_apply {i j : ι} (f : i ⟶ j)
    (y : ((subrepresentationDiagram X F).obj i).obj.V) :
    (((subrepresentationDiagram X F).map f).hom.hom y).val = y.val :=
  (congrArg Subtype.val (TopRep.subrepresentationLift_apply _ _ _ _ _ y)).trans
    (TopRep.subrepresentationι_apply _ _ _ y)

/-- **A directed family covering `X` exhibits it as a filtered colimit on underlying sets.** If
the index order is directed and every vector of `X` lies in some `F i`, then
`subrepresentationCocone` is a colimit cocone on underlying sets. -/
noncomputable def isColimitForgetSubrepresentationCocone [IsDirectedOrder ι]
    (hF : ∀ x : X.obj.V, ∃ i, x ∈ F i) :
    IsColimit ((smoothDiscreteι R G ⋙ forget (TopRep R G)).mapCocone
      (subrepresentationCocone X F)) :=
  Types.FilteredColimit.isColimitOf' _ _
    (fun x ↦ by
      obtain ⟨i, hx⟩ := hF x
      exact ⟨i, ⟨x, hx⟩, (subrepresentationCocone_ι_app_hom_apply X F i ⟨x, hx⟩).symm⟩)
    fun i x y h ↦ ⟨i, 𝟙 i, congrArg _ <| Subtype.ext <|
      (subrepresentationCocone_ι_app_hom_apply X F i x).symm.trans
        (h.trans (subrepresentationCocone_ι_app_hom_apply X F i y))⟩

end Diagram

/-! ### Continuous cohomology as a colimit -/

section Cohomology

variable {R : Type v} [Ring R] [TopologicalSpace R] [IsTopologicalGroup G] [CompactSpace G]
  (X : SmoothDiscreteTopRep.{v, u, u} R G)
  {ι : Type w'} [Preorder ι] [IsDirectedOrder ι]
  (F : ι →o Subrepresentation X.obj.ρ.toRepresentation)
  (hF : ∀ x : X.obj.V, ∃ i, x ∈ F i)
include hF

/-- **Continuous cohomology of a directed union of subrepresentations.** For a compact group `G`, a
smooth discrete representation `X` and a directed family `F` of subrepresentations covering `X`,
in every degree `n` the coefficient maps of the inclusions exhibit `Hⁿ(G, X)` as the colimit of
the `Hⁿ(G, F i)`. -/
noncomputable def isColimitContinuousCohomologySubrepresentationCocone (n : ℕ) :
    IsColimit ((smoothDiscreteι R G ⋙
      continuousCohomologyFunctor R G n).mapCocone
        (subrepresentationCocone X F)) :=
  have : Nonempty ι := ⟨(hF 0).choose⟩
  isColimitMapCoconeOfIsColimitForget (isColimitForgetSubrepresentationCocone X F hF) n

/-- **Every class comes from a member of the family.** For a compact group `G`, a smooth discrete
representation `X` and a directed family `F` of subrepresentations covering `X`, every class of
`Hⁿ(G, X)` is the image of a class of `Hⁿ(G, F i)` for some `i`. -/
theorem exists_coeffMap_subrepresentationCocone_eq {n : ℕ} (x : continuousCohomology n X.obj) :
    ∃ (i : ι) (y : continuousCohomology n ((subrepresentationDiagram X F).obj i).obj),
      ((continuousCohomologyFunctor _ _ n).map
          ((subrepresentationCocone X F).ι.app i).hom).hom y = x :=
  have : Nonempty ι := ⟨(hF 0).choose⟩
  exists_coeffMap_eq_of_isColimit (isColimitForgetSubrepresentationCocone X F hF) x

/-- **Vanishing descends to a larger member of the family.** For a compact group `G`, a smooth
discrete representation `X` and a directed family `F` of subrepresentations covering `X`, a class
of `Hⁿ(G, F i)` that vanishes in `Hⁿ(G, X)` already vanishes in `Hⁿ(G, F j)` for some `j ≥ i`. -/
theorem exists_coeffMap_subrepresentationDiagram_map_eq_zero {n : ℕ} {i : ι}
    (y : continuousCohomology n ((subrepresentationDiagram X F).obj i).obj)
    (hy : ((continuousCohomologyFunctor _ _ n).map
        ((subrepresentationCocone X F).ι.app i).hom).hom y = 0) :
    ∃ (j : ι) (f : i ⟶ j),
        ((continuousCohomologyFunctor _ _ n).map
            ((subrepresentationDiagram X F).map f).hom).hom y = 0 :=
  exists_coeffMap_eq_zero_of_isColimit (isColimitForgetSubrepresentationCocone X F hF) y hy

end Cohomology

/-! ### The chain of `aⁿ`-torsion subrepresentations -/

section PowTorsion

variable {R : Type v} [CommRing R] [TopologicalSpace R]

/-- The `aⁿ`-torsion subrepresentations `X[aⁿ] = {x | aⁿ • x = 0}` of a smooth discrete
representation `X` over a commutative ring (`Representation.torsionBySubrepresentation`), an
increasing chain indexed by `n`. It covers `X` exactly when `X` is `a`-primary torsion. -/
def powTorsionBy (X : SmoothDiscreteTopRep.{v, u, w} R G) (a : R) :
    ℕ →o Subrepresentation X.obj.ρ.toRepresentation where
  toFun n := X.obj.ρ.toRepresentation.torsionBySubrepresentation (a ^ n)
  monotone' _ _ h x := by
    simpa only [Representation.mem_torsionBySubrepresentation, Submodule.mem_torsionBy_iff] using
      Submodule.torsionBy_le_torsionBy_of_dvd (M := X.obj.V) _ _ (pow_dvd_pow a h) (x := x)

/-- A vector lies in the `aⁿ`-torsion subrepresentation exactly when `aⁿ` kills it. -/
@[simp]
theorem mem_powTorsionBy {X : SmoothDiscreteTopRep.{v, u, w} R G} {a : R} {n : ℕ}
    {x : X.obj.V} : x ∈ powTorsionBy X a n ↔ a ^ n • x = 0 :=
  Representation.mem_torsionBySubrepresentation

/-- The `aⁿ`-torsion subrepresentation has underlying submodule `X[aⁿ]`. -/
@[simp]
theorem toSubmodule_powTorsionBy (X : SmoothDiscreteTopRep.{v, u, w} R G) (a : R) (n : ℕ) :
    (powTorsionBy X a n).toSubmodule = Submodule.torsionBy R X.obj.V (a ^ n) :=
  Representation.toSubmodule_torsionBySubrepresentation _ _

/-- **Continuous cohomology of an `a`-primary torsion representation.** For a compact group `G` and
a smooth discrete representation `X` in which every vector is killed by a power of `a`, in every
degree `n` the coefficient maps of the inclusions exhibit `Hⁿ(G, X)` as the colimit of the
`Hⁿ(G, X[aᵏ])` over `k`. -/
noncomputable def isColimitContinuousCohomologyPowTorsionBy [IsTopologicalGroup G]
    [CompactSpace G] (X : SmoothDiscreteTopRep.{v, u, u} R G) (a : R)
    (hX : ∀ x : X.obj.V, ∃ k : ℕ, a ^ k • x = 0) (n : ℕ) :
    IsColimit ((smoothDiscreteι R G ⋙
      continuousCohomologyFunctor R G n).mapCocone
        (subrepresentationCocone X (powTorsionBy X a))) :=
  isColimitContinuousCohomologySubrepresentationCocone X (powTorsionBy X a)
    (fun x ↦ (hX x).imp fun _ ↦ mem_powTorsionBy.2) n

end PowTorsion

end TauCeti.SmoothDiscreteTopRep
