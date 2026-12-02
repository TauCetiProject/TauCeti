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

/-!
# The universal property of the topological abelianization

The topological abelianization `G ⧸ closure [G, G]` of a topological group `G` is the universal
continuous homomorphism from `G` to a commutative `T1` topological group: more generally, any
homomorphism `χ : G →* A` to a commutative group `A` with closed kernel kills every commutator, so
its closed kernel contains the closure of the commutator subgroup, and it factors uniquely through
the quotient (`TopologicalAbelianization.liftOfIsClosedKer`). When `χ` is continuous into a `T1`
group, its kernel is closed and the factorization upgrades to a continuous homomorphism
`TopologicalAbelianization.lift`. This is the topological counterpart of
`Group.Abelianization.lift`; it is what identifies the abelianization of a concrete profinite group
with an abelian profinite group given by its universal property.

## Main definitions

* `TopologicalAbelianization.liftOfIsClosedKer`: the homomorphism
  `TopologicalAbelianization G →* A` induced by a homomorphism `G →* A` into a commutative group
  with closed kernel.
* `TopologicalAbelianization.lift`: the continuous homomorphism
  `TopologicalAbelianization G →ₜ* A` induced by a continuous homomorphism `G →ₜ* A` into a
  commutative `T1` group.

## Main results

* `TopologicalAbelianization.topologicalClosure_commutator_le_ker_of_isClosed`,
  `TopologicalAbelianization.topologicalClosure_commutator_le_ker`: the closure of the
  commutator subgroup lies in the kernel of every homomorphism to a commutative group with closed
  kernel (in particular, every continuous homomorphism to a commutative `T1` group).
* `TopologicalAbelianization.liftOfIsClosedKer_mk`,
  `TopologicalAbelianization.liftOfIsClosedKer_comp_mk'`,
  `TopologicalAbelianization.isOpen_ker_liftOfIsClosedKer`: evaluation, composition, and openness
  of the kernel of `liftOfIsClosedKer`.
* `TopologicalAbelianization.liftOfIsClosedKer_toMonoidHom`: compatibility of `liftOfIsClosedKer`
  with `lift`.
* `TopologicalAbelianization.lift_mk`, `TopologicalAbelianization.lift_unique`:
  the continuous factorisation and its uniqueness.
* `TopologicalAbelianization.hom_ext`: a continuous homomorphism out of the topological
  abelianization is determined by its values on the classes of elements of `G`.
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

/-- Composing `liftOfIsClosedKer χ hχ` with the quotient projection recovers `χ`. -/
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

section Lift

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [T1Space A]

/-- The closure of the commutator subgroup lies in the kernel of every continuous homomorphism to
a commutative `T1` group: the kernel is closed and contains all commutators. -/
theorem topologicalClosure_commutator_le_ker (f : G →ₜ* A) :
    (commutator G).topologicalClosure ≤ (f : G →* A).ker :=
  topologicalClosure_commutator_le_ker_of_isClosed f.toMonoidHom
    (isClosed_singleton.preimage f.continuous)

/-- **The universal property of the topological abelianization.** A continuous homomorphism from
`G` to a commutative `T1` group factors through `TopologicalAbelianization G`. -/
noncomputable def lift (f : G →ₜ* A) : TopologicalAbelianization G →ₜ* A :=
  ContinuousMonoidHom.quotientLift f _ (topologicalClosure_commutator_le_ker f)

/-- `liftOfIsClosedKer` agrees with the underlying homomorphism of `lift` on continuous
homomorphisms into a commutative `T1` group. -/
@[simp]
theorem liftOfIsClosedKer_toMonoidHom (f : G →ₜ* A) (hf : IsClosed ((f : G →* A).ker : Set G)) :
    liftOfIsClosedKer (f : G →* A) hf = (lift f : TopologicalAbelianization G →* A) := by
  ext g
  simp [lift]

/-- The lift of `f` evaluates as `f` on the class of an element. -/
@[simp]
theorem lift_mk (f : G →ₜ* A) (x : G) : lift f (x : TopologicalAbelianization G) = f x :=
  ContinuousMonoidHom.quotientLift_mk f _ _ x

/-- The lift of `f` composed with the projection is `f`. -/
@[simp]
theorem lift_comp_quotientMk (f : G →ₜ* A) :
    (lift f).comp (Subgroup.quotientMkContinuousMonoidHom (commutator G).topologicalClosure) = f :=
  ContinuousMonoidHom.quotientLift_comp_quotientMk f _ _

/-- A continuous homomorphism out of the topological abelianization that agrees with `f` on
classes is the lift of `f`. -/
theorem lift_unique (f : G →ₜ* A) (g : TopologicalAbelianization G →ₜ* A)
    (hg : ∀ x : G, g (x : TopologicalAbelianization G) = f x) : g = lift f :=
  ContinuousMonoidHom.quotientLift_unique f _ _ g hg

end Lift

/-- Two continuous homomorphisms out of the topological abelianization that agree on the classes
of elements of `G` are equal. -/
@[ext]
theorem hom_ext {B : Type*} [Monoid B] [TopologicalSpace B]
    {g g' : TopologicalAbelianization G →ₜ* B}
    (h : ∀ x : G, g (x : TopologicalAbelianization G) = g' x) : g = g' :=
  ContinuousMonoidHom.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact h x

end TopologicalAbelianization
