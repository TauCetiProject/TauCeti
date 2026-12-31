/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# The universal property of the topological abelianization

The topological abelianization `G ⧸ closure [G, G]` of a topological group `G` is the universal
continuous homomorphism from `G` to a commutative `T1` topological group: more generally, any
homomorphism `χ : G →* A` to a commutative group `A` with closed kernel kills every commutator, so
its closed kernel contains the closure of the commutator subgroup, and it factors uniquely through
the quotient (`TopologicalAbelianization.liftOfIsClosedKer`). When `χ` is continuous into a `T1`
group, its kernel is closed and the factorization upgrades to a continuous homomorphism;
`TopologicalAbelianization.lift` packages this as an equivalence between continuous homomorphisms
out of `G` and out of the quotient. This is the topological counterpart of
`Group.Abelianization.lift`; it is what identifies the abelianization of a concrete profinite group
with an abelian profinite group given by its universal property.

## Main definitions

* `TopologicalAbelianization.liftOfIsClosedKer`: the homomorphism
  `TopologicalAbelianization G →* A` induced by a homomorphism `G →* A` into a commutative group
  with closed kernel.
* `TopologicalAbelianization.lift`: the equivalence between continuous homomorphisms `G →ₜ* A`
  into a commutative `T1` group and continuous homomorphisms `TopologicalAbelianization G →ₜ* A`.
* `TopologicalAbelianization.equivOfIsQuotientMap`: the isomorphism
  `TopologicalAbelianization G ≃ₜ* A` induced by a quotient homomorphism `G →ₜ* A` to a commutative
  `T1` group whose kernel lies in the closure of the commutator subgroup.

## Main results

* `TopologicalAbelianization.topologicalClosure_commutator_le_ker_of_isClosed`,
  `TopologicalAbelianization.topologicalClosure_commutator_le_ker`: the closure of the
  commutator subgroup lies in the kernel of every homomorphism to a commutative group with closed
  kernel (in particular, every continuous homomorphism to a commutative `T1` group).
* `TopologicalAbelianization.liftOfIsClosedKer_mk`,
  `TopologicalAbelianization.isOpen_ker_liftOfIsClosedKer`: evaluation and openness
  of the kernel of `liftOfIsClosedKer`.
* `TopologicalAbelianization.liftOfIsClosedKer_toMonoidHom`: compatibility of `liftOfIsClosedKer`
  with `lift`.
* `TopologicalAbelianization.lift_mk`, `TopologicalAbelianization.lift_comp_quotientMk`,
  `TopologicalAbelianization.lift_symm_apply`, `TopologicalAbelianization.lift_unique`:
  the continuous factorisation, its inverse and its uniqueness.
* `TopologicalAbelianization.hom_ext`: a continuous homomorphism out of the topological
  abelianization is determined by its values on the classes of elements of `G`.
* `TopologicalAbelianization.isClosed_commutator_of_ker_le`: the commutator subgroup is closed if
  it contains the kernel of a continuous homomorphism to a commutative `T1` group.
-/

public section

open TauCeti

namespace TopologicalAbelianization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section LiftOfIsClosedKer

variable {A : Type*} [CommGroup A]

/-- The closure of the commutator subgroup lies in the kernel of every homomorphism to a
commutative group whose kernel is closed. -/
theorem topologicalClosure_commutator_le_ker_of_isClosed (χ : G →* A)
    (hχ : IsClosed (χ.ker : Set G)) :
    (commutator G).topologicalClosure ≤ χ.ker :=
  (commutator G).topologicalClosure_minimal (Group.Abelianization.commutator_le_ker χ) hχ

/-- A homomorphism `χ : G →* A` into a commutative group with closed kernel factors through
`TopologicalAbelianization G`. -/
def liftOfIsClosedKer (χ : G →* A) (hχ : IsClosed (χ.ker : Set G)) :
    TopologicalAbelianization G →* A :=
  QuotientGroup.lift (commutator G).topologicalClosure χ
    (topologicalClosure_commutator_le_ker_of_isClosed χ hχ)

/-- On the class of `g : G`, `liftOfIsClosedKer χ hχ` evaluates to `χ g`. -/
@[simp]
theorem liftOfIsClosedKer_mk (χ : G →* A) (hχ : IsClosed (χ.ker : Set G)) (g : G) :
    liftOfIsClosedKer χ hχ (g : TopologicalAbelianization G) = χ g :=
  QuotientGroup.lift_mk _ _ _

/-- Composing the closed-kernel lift with the quotient projection recovers the homomorphism. -/
@[simp]
theorem liftOfIsClosedKer_comp_mk' (χ : G →* A) (hχ : IsClosed (χ.ker : Set G)) :
    (liftOfIsClosedKer χ hχ).comp (QuotientGroup.mk' (commutator G).topologicalClosure) = χ := by
  ext g
  exact liftOfIsClosedKer_mk χ hχ g

/-- If `χ : G →* A` has open kernel, then `liftOfIsClosedKer` also has open kernel in
`TopologicalAbelianization G`. -/
theorem isOpen_ker_liftOfIsClosedKer (χ : G →* A) (hχ : IsOpen (χ.ker : Set G)) :
    IsOpen ((liftOfIsClosedKer χ (χ.ker.isClosed_of_isOpen hχ)).ker :
      Set (TopologicalAbelianization G)) := by
  rw [liftOfIsClosedKer, QuotientGroup.ker_lift]
  exact QuotientGroup.isOpenMap_coe _ hχ

end LiftOfIsClosedKer

/-- Two continuous homomorphisms out of the topological abelianization that agree on the classes
of elements of `G` are equal. -/
@[ext]
theorem hom_ext {B : Type*} [Monoid B] [TopologicalSpace B]
    {g g' : TopologicalAbelianization G →ₜ* B}
    (h : ∀ x : G, g (x : TopologicalAbelianization G) = g' x) : g = g' :=
  ContinuousMonoidHom.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact h x

section Lift

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [T1Space A]

/-- The closure of the commutator subgroup lies in the kernel of every continuous homomorphism to
a commutative `T1` group: the kernel is closed and contains all commutators. -/
theorem topologicalClosure_commutator_le_ker (f : G →ₜ* A) :
    (commutator G).topologicalClosure ≤ (f : G →* A).ker :=
  topologicalClosure_commutator_le_ker_of_isClosed f.toMonoidHom
    (isClosed_singleton.preimage f.continuous)

/-- **The universal property of the topological abelianization.** Continuous homomorphisms from
`G` to a commutative `T1` group correspond to continuous homomorphisms out of
`TopologicalAbelianization G`: `lift f` factors `f` through the quotient, and the inverse
composes with the quotient projection. -/
noncomputable def lift : (G →ₜ* A) ≃ (TopologicalAbelianization G →ₜ* A) :=
  ((Subgroup.quotientContinuousMonoidHomEquiv (commutator G).topologicalClosure).trans
    (Equiv.subtypeUnivEquiv topologicalClosure_commutator_le_ker)).symm

/-- The lift of `f` evaluates as `f` on the class of an element. -/
@[simp]
theorem lift_mk (f : G →ₜ* A) (x : G) : lift f (x : TopologicalAbelianization G) = f x := by
  simp [lift]

/-- The inverse of `lift` composes with the quotient projection. -/
@[simp]
theorem lift_symm_apply (F : TopologicalAbelianization G →ₜ* A) :
    lift.symm F =
      F.comp (QuotientTopGroup.mk (commutator G).topologicalClosure) :=
  lift.symm_apply_eq.2 <| hom_ext fun x ↦ by simp

/-- The lift of `f` composed with the projection is `f`. -/
@[simp]
theorem lift_comp_quotientMk (f : G →ₜ* A) :
    (lift f).comp (QuotientTopGroup.mk (commutator G).topologicalClosure) = f :=
  lift_symm_apply (lift f) ▸ lift.symm_apply_apply f

/-- The underlying homomorphism of `lift f` composed with the projection is `f`: the form of
`lift_comp_quotientMk` for plain monoid homomorphisms. -/
@[simp]
theorem coe_lift_comp_mk' (f : G →ₜ* A) :
    (lift f : TopologicalAbelianization G →* A).comp
        (QuotientGroup.mk' (commutator G).topologicalClosure : G →* TopologicalAbelianization G) =
      f :=
  MonoidHom.ext (lift_mk f)

/-- A continuous homomorphism out of the topological abelianization that agrees with `f` on
classes is the lift of `f`. -/
theorem lift_unique (f : G →ₜ* A) (g : TopologicalAbelianization G →ₜ* A)
    (hg : ∀ x : G, g (x : TopologicalAbelianization G) = f x) : g = lift f :=
  hom_ext fun x ↦ by simp [hg]

/-- `liftOfIsClosedKer` agrees with the underlying homomorphism of `lift` on continuous
homomorphisms into a commutative `T1` group. -/
@[simp]
theorem liftOfIsClosedKer_toMonoidHom (f : G →ₜ* A) (hf : IsClosed ((f : G →* A).ker : Set G)) :
    liftOfIsClosedKer (f : G →* A) hf = (lift f : TopologicalAbelianization G →* A) := by
  ext g
  simp

omit [IsTopologicalGroup G] in
/-- If the commutator subgroup of `G` contains the kernel of a continuous homomorphism to a
commutative `T1` group, then it is closed, because it is equal to that kernel. -/
theorem isClosed_commutator_of_ker_le (f : G →ₜ* A) (hf : (f : G →* A).ker ≤ commutator G) :
    IsClosed (commutator G : Set G) := by
  rw [(Group.Abelianization.commutator_le_ker (f : G →* A)).antisymm hf]
  exact isClosed_singleton.preimage f.continuous

/-- **A quotient homomorphism to a commutative group that kills only the closure of the commutator
subgroup is the topological abelianization**: if `f : G →ₜ* A` is a quotient map to a commutative
`T1` group and its kernel lies in the closure of the commutator subgroup, then `f` induces an
isomorphism of topological groups `TopologicalAbelianization G ≃ₜ* A`. -/
noncomputable def equivOfIsQuotientMap (f : G →ₜ* A) (hf : Topology.IsQuotientMap f)
    (hker : (f : G →* A).ker ≤ (commutator G).topologicalClosure) :
    TopologicalAbelianization G ≃ₜ* A :=
  (Subgroup.quotientContinuousMulEquivOfEq
      ((topologicalClosure_commutator_le_ker f).antisymm hker)).trans
    (ContinuousMulEquiv.quotientKerEquivOfSurjective (f : G →* A) hf.isStrictMap hf.surjective)

/-- The isomorphism `equivOfIsQuotientMap f` sends the class of `x` to `f x`. -/
@[simp]
theorem equivOfIsQuotientMap_mk (f : G →ₜ* A) (hf : Topology.IsQuotientMap f)
    (hker : (f : G →* A).ker ≤ (commutator G).topologicalClosure) (x : G) :
    equivOfIsQuotientMap f hf hker (x : TopologicalAbelianization G) = f x := by
  simp [equivOfIsQuotientMap]

/-- The inverse of `equivOfIsQuotientMap f` sends `f x` to the class of `x`. -/
@[simp]
theorem equivOfIsQuotientMap_symm_apply (f : G →ₜ* A) (hf : Topology.IsQuotientMap f)
    (hker : (f : G →* A).ker ≤ (commutator G).topologicalClosure) (x : G) :
    (equivOfIsQuotientMap f hf hker).symm (f x) = (x : TopologicalAbelianization G) := by
  rw [ContinuousMulEquiv.symm_apply_eq, equivOfIsQuotientMap_mk]

end Lift

end TopologicalAbelianization
