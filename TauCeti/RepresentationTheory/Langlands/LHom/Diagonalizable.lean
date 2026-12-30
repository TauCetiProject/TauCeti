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

* `TauCeti.Langlands.LHom.equivMapDomain`: the L-homomorphisms between diagonalizable groups with
  arbitrary actions of `W` are the pairs of a homomorphism of character groups that induces an
  equivariant homomorphism, and a continuous crossed cocycle.
* `TauCeti.Langlands.LHom.diagonalizableCocycleEquiv`: continuous crossed cocycles with values in
  the points of a diagonalizable group, in terms of characters.
* `TauCeti.Langlands.LHom.diagonalizableEquiv`: the classification of the L-homomorphisms between
  diagonalizable groups, if `W` acts through its actions on the character groups.

## Main results

* `TauCeti.Langlands.LHom.pointsMulEquiv_pointHom_left`: the formula for the point homomorphism.
* `TauCeti.Langlands.LHom.diagonalizableEquiv_comp_fst`,
  `TauCeti.Langlands.LHom.diagonalizableEquiv_comp_snd_apply`: the pair of a composite.
* `TauCeti.Langlands.LHom.isAdmissible_of_diagonalizable`: L-homomorphisms to the L-group of a
  diagonalizable group are admissible.

## References

* A. Borel, *Automorphic L-functions*, §§9, 15.1.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup

namespace TauCeti.Langlands.LHom

universe u w

-- The character groups may lie in a smaller universe than `E`, as for `GL₁` with the group `ℤ`.
variable {E : Type (max u w)} [TopologicalSpace E] {G G' : Type w} [CommGroup G] [CommGroup G']
  {W : Type*} [Group W] [TopologicalSpace W] {β : W →* MulAut G} {β' : W →* MulAut G'}

section MapDomain

variable [CommRing E] [IsDomain E] {σ : W →* Aut (_root_.CommHopfAlgCat.of E (MonoidAlgebra E G))}
  {τ : W →* Aut (_root_.CommHopfAlgCat.of E (MonoidAlgebra E G'))}

/-- **L-homomorphisms between diagonalizable groups with arbitrary actions.** Over a domain, every
homomorphism `D(G) → D(G')` is induced by a homomorphism `f : G' →* G` of character groups. So the
L-homomorphisms are the pairs of an `f` that induces an equivariant homomorphism, and a continuous
crossed cocycle. -/
def equivMapDomain : LHom σ τ ≃
    {f : G' →* G // ∀ w, (τ w).asIso.hom ≫
        _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom E f) =
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom E f) ≫ (σ w).asIso.hom} ×
      {a : CrossedCocycle (pointsAction τ E) // Continuous a} where
  toFun φ := (⟨MonoidAlgebra.mapDomainOfBialgHom φ.hom.hom, fun w ↦ by
    simpa only [MonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom,
      _root_.CommHopfAlgCat.ofHom_hom] using φ.asIso_hom_comp_hom w⟩,
    ⟨φ.cocycle, φ.continuous_cocycle⟩)
  invFun p := ofIsCocomm _ p.fst.property p.snd.val p.snd.property
  left_inv φ := LHom.ext (by simp) (by simp)
  right_inv p := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

@[simp]
theorem coe_equivMapDomain_fst (φ : LHom σ τ) :
    ((equivMapDomain φ).fst : G' →* G) = MonoidAlgebra.mapDomainOfBialgHom φ.hom.hom :=
  (rfl)

@[simp]
theorem coe_equivMapDomain_snd (φ : LHom σ τ) :
    ((equivMapDomain φ).snd : CrossedCocycle (pointsAction τ E)) = φ.cocycle :=
  (rfl)

@[simp]
theorem equivMapDomain_symm_apply
    (p : {f : G' →* G // ∀ w, (τ w).asIso.hom ≫
        _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom E f) =
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom E f) ≫ (σ w).asIso.hom} ×
      {a : CrossedCocycle (pointsAction τ E) // Continuous a}) :
    equivMapDomain.symm p = ofIsCocomm (_root_.CommHopfAlgCat.ofHom
      (MonoidAlgebra.mapDomainBialgHom E p.fst.val)) p.fst.property p.snd.val p.snd.property :=
  (rfl)

/-- In terms of characters, the point homomorphism of an L-homomorphism between diagonalizable
groups takes `(χ, w)` to `((χ ∘ f) * c w, w)`. Here `f` is the homomorphism of character groups, and
`c w` is the character of the value of the cocycle at `w`. -/
theorem pointsMulEquiv_pointHom_left [IsTopologicalSemiring E] (φ : LHom σ τ) (x : LGroup σ E) :
    pointsMulEquiv (φ.pointHom x).left =
      (pointsMulEquiv x.left).comp (MonoidAlgebra.mapDomainOfBialgHom φ.hom.hom) *
        pointsMulEquiv (φ.cocycle x.right) := by
  rw [pointHom_left, map_mul, ← pointsMulEquiv_pointsMap, pointsMap,
    MonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom]

/-- In terms of characters, the cocycle of a composite `(f', c') ∘ (f, c)` is
`w ↦ (c w ∘ f') * c' w`. -/
theorem pointsMulEquiv_comp_cocycle_apply [IsTopologicalSemiring E] {A : _root_.CommHopfAlgCat E}
    {υ : W →* Aut A} (ψ : LHom σ τ) (φ : LHom υ σ) (w : W) :
    pointsMulEquiv ((ψ.comp φ).cocycle w) =
      (pointsMulEquiv (φ.cocycle w)).comp (MonoidAlgebra.mapDomainOfBialgHom ψ.hom.hom) *
        pointsMulEquiv (ψ.cocycle w) := by
  rw [comp_cocycle_apply, ← pointHom_left ψ ⟨φ.cocycle w, w⟩, pointsMulEquiv_pointHom_left]

end MapDomain

section Equiv

variable [CommRing E]

section Cocycle

variable [ContinuousAdd E] [ContinuousConstSMul E E]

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
    (diagonalizableCocycleEquiv E β' a).val w = pointsMulEquiv (a.val w) := by
  rw [diagonalizableCocycleEquiv, Equiv.subtypeEquiv_apply, CrossedCocycle.mapEquiv_apply]

/-- The cocycle of points is the pointwise point of the cocycle of characters. -/
@[simp]
theorem diagonalizableCocycleEquiv_symm_apply
    (c : {c : CrossedCocycle (β'.dualAction Eˣ) // ∀ g, Continuous fun w ↦ c w g}) (w : W) :
    ((diagonalizableCocycleEquiv E β').symm c).val w =
      (pointsMulEquiv (R := E)).symm (c.val w) := by
  rw [MulEquiv.eq_symm_apply, ← diagonalizableCocycleEquiv_apply, Equiv.apply_symm_apply]

variable [IsDomain E]

/-- **L-homomorphisms between diagonalizable groups.** Over a topological domain they are the pairs
`(f, c)` of an equivariant homomorphism `f` of character groups, in the opposite direction, and a
crossed cocycle `c` with values in `G' →* Eˣ` such that `w ↦ c w g` is continuous for every `g`. -/
def diagonalizableEquiv : LHom (β.diagonalizableAction E) (β'.diagonalizableAction E) ≃
    {f : G' →* G // ∀ w g, f (β' w g) = β w (f g)} ×
      {c : CrossedCocycle (β'.dualAction Eˣ) // ∀ g, Continuous fun w ↦ c w g} :=
  equivMapDomain.trans <| .prodCongr
    (.subtypeEquivRight fun _ ↦ forall_congr' fun _ ↦
      MonoidHom.diagonalizableAction_hom_comp_mapDomain_iff)
    (diagonalizableCocycleEquiv E β')

/-- The first component is the homomorphism of character groups. -/
@[simp]
theorem diagonalizableEquiv_fst (φ : LHom (β.diagonalizableAction E) (β'.diagonalizableAction E)) :
    (diagonalizableEquiv φ).fst.val = MonoidAlgebra.mapDomainOfBialgHom φ.hom.hom := by
  rw [diagonalizableEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Equiv.subtypeEquivRight_apply_coe, coe_equivMapDomain_fst]

/-- The second component is the cocycle, read in characters. -/
@[simp]
theorem diagonalizableEquiv_snd_apply
    (φ : LHom (β.diagonalizableAction E) (β'.diagonalizableAction E)) (w : W) :
    (diagonalizableEquiv φ).snd.val w = pointsMulEquiv (φ.cocycle w) := by
  rw [diagonalizableEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    diagonalizableCocycleEquiv_apply, coe_equivMapDomain_snd]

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

/-- The identity is the pair of the identity of the character group and the trivial cocycle. -/
@[simp]
theorem diagonalizableEquiv_id : diagonalizableEquiv (LHom.id (β.diagonalizableAction E)) =
    (⟨.id G, fun _ _ ↦ by simp⟩, ⟨1, fun _ ↦ by simpa using continuous_const⟩) :=
  Prod.ext (Subtype.ext (by simp)) (Subtype.ext (CrossedCocycle.ext fun _ ↦ by simp))

end Cocycle

section Comp

variable [IsTopologicalSemiring E] [IsDomain E] {G'' : Type w} [CommGroup G'']
  {β'' : W →* MulAut G''}

/-- The homomorphism of character groups of a composite is the composite in the other order. -/
theorem diagonalizableEquiv_comp_fst
    (ψ : LHom (β'.diagonalizableAction E) (β''.diagonalizableAction E))
    (φ : LHom (β.diagonalizableAction E) (β'.diagonalizableAction E)) :
    (diagonalizableEquiv (ψ.comp φ)).fst.val =
      (diagonalizableEquiv φ).fst.val.comp (diagonalizableEquiv ψ).fst.val := by
  simp

/-- The cocycle of a composite `(f', c') ∘ (f, c)` is `w ↦ (c w ∘ f') * c' w`. -/
-- Not `@[simp]`: `diagonalizableEquiv_snd_apply` already simplifies the left-hand side.
theorem diagonalizableEquiv_comp_snd_apply
    (ψ : LHom (β'.diagonalizableAction E) (β''.diagonalizableAction E))
    (φ : LHom (β.diagonalizableAction E) (β'.diagonalizableAction E)) (w : W) :
    (diagonalizableEquiv (ψ.comp φ)).snd.val w =
      ((diagonalizableEquiv φ).snd.val w).comp (diagonalizableEquiv ψ).fst.val *
        (diagonalizableEquiv ψ).snd.val w := by
  rw [diagonalizableEquiv_snd_apply, pointsMulEquiv_comp_cocycle_apply,
    diagonalizableEquiv_snd_apply, diagonalizableEquiv_snd_apply, diagonalizableEquiv_fst]

end Comp

end Equiv

/-- **Every L-homomorphism to the L-group of a diagonalizable group is admissible**, over a field of
characteristic zero. -/
theorem isAdmissible_of_diagonalizable [Field E] [IsTopologicalSemiring E] [CharZero E]
    {A : _root_.CommHopfAlgCat.{max u w} E} {σ : W →* Aut A}
    {τ : W →* Aut (_root_.CommHopfAlgCat.of E (MonoidAlgebra E G'))} [Finite τ.range]
    (φ : LHom σ τ) : φ.IsAdmissible :=
  isAdmissible_of_forall_isSemisimplePoint DiagonalizableGroup.isSemisimplePoint φ

end TauCeti.Langlands.LHom
