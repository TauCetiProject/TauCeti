/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Automorphism
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible
public import TauCeti.RepresentationTheory.Langlands.LHom.Commutative
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Topology

/-!
# L-homomorphisms between diagonalizable groups

Let a group `W` act on commutative groups `G` and `G'` through `β` and `β'`, and hence on the
diagonalizable groups `D(G)` and `D(G')` over a topological ring `E`. The points of `D(G')` are the
homomorphisms `G' →* Eˣ`. If `E` is a domain, the homomorphisms `D(G) → D(G')` are given by the
homomorphisms `f : G' →* G` of character groups. So an L-homomorphism from the L-group of `D(G)` to
that of `D(G')` is a pair `(f, c)` of a `W`-equivariant homomorphism `f : G' →* G` and a crossed
cocycle `c : W → (G' →* Eˣ)` for the dual action, such that `w ↦ c w g` is continuous for all `g`.
There is no relation between `f` and `c`, because `D(G')` is commutative. The point homomorphism
takes `(χ, w)` to `((χ ∘ f) * c w, w)`.

Over a field of characteristic zero all points of a diagonalizable group are semisimple, so every
L-homomorphism to its L-group is admissible. This applies to the dual group of a torus.

## Main definitions

* `TauCeti.Langlands.LHom.diagonalizableCocycleEquiv`: continuous crossed cocycles with values in
  the points of a diagonalizable group, in terms of characters.
* `TauCeti.Langlands.LHom.diagonalizableEquiv`: the classification of the L-homomorphisms between
  diagonalizable groups.

## Main results

* `TauCeti.Langlands.LHom.pointsMulEquiv_pointHom_left`: the formula for the point homomorphism.
* `TauCeti.Langlands.LHom.isAdmissible_of_diagonalizable`: L-homomorphisms to the L-group of a
  diagonalizable group are admissible.

## References

* A. Borel, *Automorphic L-functions*, §§9, 15.1.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [TopologicalSpace E] {G G' : Type u} [CommGroup G] [CommGroup G']
  {W : Type*} [Group W] [TopologicalSpace W] {β : W →* MulAut G} {β' : W →* MulAut G'}

section Equiv

variable [CommRing E] [IsTopologicalSemiring E]

variable (E β') in
/-- **Continuous crossed cocycles with values in a diagonalizable group.** They are the crossed
cocycles `c` with values in the homomorphisms `G' →* Eˣ`, such that `w ↦ c w g` is continuous for
every `g`. -/
def diagonalizableCocycleEquiv :
    {a : CrossedCocycle (pointsAction (β'.diagonalizableAction E) E) // Continuous a} ≃
      {c : CrossedCocycle (β'.dualAction Eˣ) // ∀ g, Continuous fun w ↦ c w g} :=
  (CrossedCocycle.mapEquiv pointsMulEquiv
      (β'.pointsMulEquiv_pointsAction_diagonalizableAction E)).subtypeEquiv fun a ↦ by
    simp only [continuous_iff_pointsMulEquiv, CrossedCocycle.mapEquiv_apply]

/-- The cocycle of characters is the pointwise character of the cocycle of points. -/
@[simp]
theorem diagonalizableCocycleEquiv_apply
    (a : {a : CrossedCocycle (pointsAction (β'.diagonalizableAction E) E) // Continuous a})
    (w : W) :
    (diagonalizableCocycleEquiv E β' a).val w = pointsMulEquiv (a.val w) :=
  CrossedCocycle.mapEquiv_apply ..

/-- The cocycle of points is the pointwise point of the cocycle of characters. -/
@[simp]
theorem diagonalizableCocycleEquiv_symm_apply
    (c : {c : CrossedCocycle (β'.dualAction Eˣ) // ∀ g, Continuous fun w ↦ c w g}) (w : W) :
    ((diagonalizableCocycleEquiv E β').symm c).val w =
      (pointsMulEquiv (R := E)).symm (c.val w) :=
  CrossedCocycle.mapEquiv_symm_apply ..

variable [IsDomain E]

/-- **L-homomorphisms between diagonalizable groups.** Over a topological domain they are the pairs
`(f, c)` of an equivariant homomorphism `f` of character groups, in the opposite direction, and a
crossed cocycle `c` with values in `G' →* Eˣ` such that `w ↦ c w g` is continuous for every `g`. -/
def diagonalizableEquiv : LHom (β.diagonalizableAction E) (β'.diagonalizableAction E) ≃
    {f : G' →* G // ∀ w g, f (β' w g) = β w (f g)} ×
      {c : CrossedCocycle (β'.dualAction Eˣ) // ∀ g, Continuous fun w ↦ c w g} :=
  equivOfIsCocomm.trans <| .prodCongr
    ((MonoidAlgebra.mapDomainBialgHomEquiv.trans
      (ConcreteCategory.homEquiv (X := _root_.CommHopfAlgCat.of E (MonoidAlgebra E G'))
        (Y := _root_.CommHopfAlgCat.of E (MonoidAlgebra E G))).symm).subtypeEquiv fun _ ↦
        forall_congr' fun _ ↦
          MonoidHom.diagonalizableAction_hom_comp_mapDomain_iff.symm).symm
    (diagonalizableCocycleEquiv E β')

/-- The first component is the homomorphism of character groups. -/
@[simp]
theorem diagonalizableEquiv_fst (φ : LHom (β.diagonalizableAction E) (β'.diagonalizableAction E)) :
    (diagonalizableEquiv φ).fst.val = MonoidAlgebra.mapDomainOfBialgHom φ.hom.hom :=
  congrArg (fun f : _root_.CommHopfAlgCat.of E (MonoidAlgebra E G') ⟶
    _root_.CommHopfAlgCat.of E (MonoidAlgebra E G) ↦ MonoidAlgebra.mapDomainOfBialgHom f.hom)
      (coe_equivOfIsCocomm_fst φ)

/-- The second component is the cocycle, read in characters. -/
@[simp]
theorem diagonalizableEquiv_snd_apply
    (φ : LHom (β.diagonalizableAction E) (β'.diagonalizableAction E)) (w : W) :
    (diagonalizableEquiv φ).snd.val w = pointsMulEquiv (φ.cocycle w) := by
  rw [← coe_equivOfIsCocomm_snd φ]
  exact diagonalizableCocycleEquiv_apply (equivOfIsCocomm φ).snd w

/-- The homomorphism of groups in the L-homomorphism of `(f, c)` is induced by `f`. -/
@[simp]
theorem diagonalizableEquiv_symm_hom
    (p : {f : G' →* G // ∀ w g, f (β' w g) = β w (f g)} ×
      {c : CrossedCocycle (β'.dualAction Eˣ) // ∀ g, Continuous fun w ↦ c w g}) :
    (diagonalizableEquiv.symm p).hom =
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom E p.fst.val) := by
  have h := diagonalizableEquiv_fst (diagonalizableEquiv.symm p)
  rw [Equiv.apply_symm_apply] at h
  rw [h, MonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom, _root_.CommHopfAlgCat.ofHom_hom]

/-- The cocycle in the L-homomorphism of `(f, c)` has the characters `c w`. -/
@[simp]
theorem diagonalizableEquiv_symm_cocycle_apply
    (p : {f : G' →* G // ∀ w g, f (β' w g) = β w (f g)} ×
      {c : CrossedCocycle (β'.dualAction Eˣ) // ∀ g, Continuous fun w ↦ c w g}) (w : W) :
    (diagonalizableEquiv.symm p).cocycle w = (pointsMulEquiv (R := E)).symm (p.snd.val w) := by
  rw [MulEquiv.eq_symm_apply, ← diagonalizableEquiv_snd_apply, Equiv.apply_symm_apply]

/-- In terms of characters, the point homomorphism of the L-homomorphism `(f, c)` takes `(χ, w)` to
`((χ ∘ f) * c w, w)`. -/
theorem pointsMulEquiv_pointHom_left
    (φ : LHom (β.diagonalizableAction E) (β'.diagonalizableAction E))
    (x : LGroup (β.diagonalizableAction E) E) :
    pointsMulEquiv (φ.pointHom x).left =
      (pointsMulEquiv x.left).comp (diagonalizableEquiv φ).fst.val *
        (diagonalizableEquiv φ).snd.val x.right := by
  rw [pointHom_left, map_mul, diagonalizableEquiv_snd_apply, diagonalizableEquiv_fst,
    ← pointsMulEquiv_pointsMap, pointsMap, MonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom]

end Equiv

/-- **Every L-homomorphism to the L-group of a diagonalizable group is admissible**, over a field of
characteristic zero. -/
theorem isAdmissible_of_diagonalizable [Field E] [IsTopologicalSemiring E] [CharZero E]
    {A : _root_.CommHopfAlgCat.{u} E} {σ : W →* Aut A}
    {τ : W →* Aut (_root_.CommHopfAlgCat.of E (MonoidAlgebra E G'))} [Finite τ.range]
    (φ : LHom σ τ) : φ.IsAdmissible :=
  isAdmissible_of_forall_isSemisimplePoint DiagonalizableGroup.isSemisimplePoint φ

end TauCeti.Langlands.LHom
