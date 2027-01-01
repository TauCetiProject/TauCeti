/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.ContinuousInv
public import TauCeti.Topology.Algebra.Group.UCB.CompRight
public import TauCeti.Topology.Algebra.Group.UCB.Complex

/-!
# Bounded functions on a discrete group

On a discrete group every bounded continuous function is uniformly continuous for the right
uniformity. Thus `TauCeti.UCB G` is the entire algebra `G →ᵇ ℝ` (`TauCeti.UCB.discreteAlgEquiv`),
and additively `TauCeti.AddUCB A` is `A →ᵇ ℝ` (`TauCeti.AddUCB.discreteAlgEquiv`). These
two identifications preserve the supremum norm, pointwise order, constants, and left and right
translations. Since every function on a discrete space is continuous, this is the bounded-function
space used for finitely additive probabilities and discrete invariant means.

Likewise the complex algebra `TauCeti.ComplexUCB G` is `G →ᵇ ℂ`
(`TauCeti.ComplexUCB.discreteAlgEquiv`), and this identification preserves left translations and
complex conjugation.

For the same reason, precomposition `f ↦ f ∘ r` with an arbitrary map `r : G → H` into a
topological group sends `UCB H` to `UCB G`; this is `TauCeti.UCB.compRightAlgHomOfDiscrete r`.
When `r` is equivariant along a homomorphism `φ : H →* G`, in the sense that
`r (φ h * x) = h * r x`, the pullback intertwines `L_h` with `L_(φ h)`. Such maps arise as the
retractions of a discrete group onto a subgroup along a choice of right coset representatives.
The additive counterparts (`TauCeti.AddUCB.discreteAlgEquiv`,
`TauCeti.AddUCB.discreteLinearIsometryEquiv`, and `TauCeti.AddUCB.compRightAlgHomOfDiscrete`)
are generated via `to_additive`.

## References

* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Appendix G.1.
-/

public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- On a discrete group the UCB subalgebra is the entire bounded-function algebra. -/
@[to_additive (attr := simp) addUcb_eq_top
  /-- On a discrete additive group the `addUcb` subalgebra is the entire bounded-function
  algebra. -/]
theorem ucb_eq_top : ucb G = ⊤ := by
  ext f
  simp [mem_ucb_iff, nhds_discrete]

/-- On a discrete group every bounded complex function lies in `complexUCB G`. -/
@[simp]
theorem complexUCB_eq_top : complexUCB G = ⊤ := by
  ext f
  simp [mem_complexUCB_iff, nhds_discrete]

variable (G) in
/-- The canonical algebra equivalence from `ComplexUCB G` to all bounded complex functions on a
discrete group. -/
def ComplexUCB.discreteAlgEquiv : ComplexUCB G ≃ₐ[ℂ] (G →ᵇ ℂ) :=
  (Subalgebra.equivOfEq _ _ complexUCB_eq_top).trans Subalgebra.topEquiv

@[simp]
theorem ComplexUCB.discreteAlgEquiv_apply (f : ComplexUCB G) :
    ComplexUCB.discreteAlgEquiv G f = (f : G →ᵇ ℂ) :=
  (rfl)

@[simp]
theorem ComplexUCB.coe_discreteAlgEquiv_symm (f : G →ᵇ ℂ) :
    ((ComplexUCB.discreteAlgEquiv G).symm f : G →ᵇ ℂ) = f :=
  (ComplexUCB.discreteAlgEquiv G).apply_symm_apply f

/-- The inverse complex discrete identification intertwines left translation. -/
@[simp]
theorem ComplexUCB.discreteAlgEquiv_symm_compContinuous_mulLeft (g : G) (f : G →ᵇ ℂ) :
    (ComplexUCB.discreteAlgEquiv G).symm (f.compContinuous (ContinuousMap.mulLeft g⁻¹)) =
      ComplexUCB.leftTranslation g ((ComplexUCB.discreteAlgEquiv G).symm f) :=
  ComplexUCB.ext fun x ↦ by simp

/-- The inverse complex discrete identification commutes with complex conjugation. -/
@[simp]
theorem ComplexUCB.discreteAlgEquiv_symm_star (f : G →ᵇ ℂ) :
    (ComplexUCB.discreteAlgEquiv G).symm (star f) =
      star ((ComplexUCB.discreteAlgEquiv G).symm f) :=
  ComplexUCB.ext fun x ↦ by simp

namespace UCB

-- The multiplication on `G →ᵇ ℝ` is named through the ring structure: the direct instance
-- `BoundedContinuousFunction.instMul` would be translated by `to_additive` to `instAdd`.
variable (G) in
/-- The canonical algebra equivalence from UCB to all bounded functions on a discrete group. -/
@[to_additive
  /-- The canonical algebra equivalence from `AddUCB A` to all bounded functions on a discrete
  additive group. -/]
def discreteAlgEquiv :
    @AlgEquiv ℝ (UCB G) (G →ᵇ ℝ) _ _ _ NonUnitalNonAssocSemiring.toMul _ _ :=
  (Subalgebra.equivOfEq _ _ ucb_eq_top).trans Subalgebra.topEquiv

@[to_additive (attr := simp)]
theorem discreteAlgEquiv_apply (f : UCB G) : discreteAlgEquiv G f = (f : G →ᵇ ℝ) :=
  (rfl)

@[to_additive (attr := simp)]
theorem coe_discreteAlgEquiv_symm (f : G →ᵇ ℝ) :
    ((discreteAlgEquiv G).symm f : G →ᵇ ℝ) = f :=
  (discreteAlgEquiv G).apply_symm_apply f

/-- The inverse discrete identification intertwines left translation. -/
@[simp]
theorem discreteAlgEquiv_symm_compContinuous_mulLeft (g : G) (f : G →ᵇ ℝ) :
    (discreteAlgEquiv G).symm (f.compContinuous (ContinuousMap.mulLeft g⁻¹)) =
      leftTranslation g ((discreteAlgEquiv G).symm f) := by
  ext x
  simp

/-- The inverse discrete identification intertwines right translation. -/
@[simp]
theorem discreteAlgEquiv_symm_compContinuous_mulRight (g : G) (f : G →ᵇ ℝ) :
    (discreteAlgEquiv G).symm (f.compContinuous (ContinuousMap.mulRight g)) =
      rightTranslation g ((discreteAlgEquiv G).symm f) := by
  ext x
  simp

/-- The inverse discrete identification preserves and reflects the pointwise order. -/
@[to_additive (attr := simp)
  /-- The inverse discrete identification preserves and reflects the pointwise order. -/]
theorem discreteAlgEquiv_symm_le_discreteAlgEquiv_symm_iff {f h : G →ᵇ ℝ} :
    (discreteAlgEquiv G).symm f ≤ (discreteAlgEquiv G).symm h ↔ f ≤ h :=
  Iff.rfl

variable (G) in
/-- The discrete identification as a linear isometry equivalence for the supremum norm. -/
@[to_additive
  /-- The discrete identification as a linear isometry equivalence for the supremum norm. -/]
def discreteLinearIsometryEquiv : UCB G ≃ₗᵢ[ℝ] (G →ᵇ ℝ) where
  toLinearEquiv := (discreteAlgEquiv G).toLinearEquiv
  norm_map' _ := rfl

@[to_additive (attr := simp)]
theorem discreteLinearIsometryEquiv_apply (f : UCB G) :
    discreteLinearIsometryEquiv G f = (f : G →ᵇ ℝ) :=
  (rfl)

@[to_additive (attr := simp)]
theorem discreteLinearIsometryEquiv_symm_apply (f : G →ᵇ ℝ) :
    (discreteLinearIsometryEquiv G).symm f = (discreteAlgEquiv G).symm f :=
  (rfl)

section CompRight

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- On a discrete group `G`, the pullback `f ↦ f ∘ r` along an arbitrary map `r : G → H`, as a
unital algebra homomorphism from `UCB H` to `UCB G`. -/
@[to_additive
  /-- On a discrete additive group `G`, the pullback `f ↦ f ∘ r` along an arbitrary map
  `r : G → H`, as a unital algebra homomorphism from `AddUCB H` to `AddUCB G`. -/]
def compRightAlgHomOfDiscrete (r : G → H) : UCB H →ₐ[ℝ] UCB G where
  toFun f := (discreteAlgEquiv G).symm
    ((f : H →ᵇ ℝ).compContinuous ⟨r, continuous_of_discreteTopology⟩)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The pullback `f ∘ r` is the precomposition of `f` with `r`. -/
@[to_additive /-- The pullback `f ∘ r` is the precomposition of `f` with `r`. -/]
theorem coe_compRightAlgHomOfDiscrete (r : G → H) (f : UCB H) :
    (compRightAlgHomOfDiscrete r f : G →ᵇ ℝ) =
      (f : H →ᵇ ℝ).compContinuous ⟨r, continuous_of_discreteTopology⟩ :=
  (rfl)

@[to_additive (attr := simp)]
theorem compRightAlgHomOfDiscrete_apply (r : G → H) (f : UCB H) (x : G) :
    (compRightAlgHomOfDiscrete r f : G →ᵇ ℝ) x = (f : H →ᵇ ℝ) (r x) :=
  (rfl)

/-- Along a continuous homomorphism, the pullback out of a discrete group is the pullback
`TauCeti.UCB.compRightAlgHom`. -/
@[to_additive (attr := simp)
  /-- Along a continuous additive homomorphism, the pullback out of a discrete additive group is
  the pullback `TauCeti.AddUCB.compRightAlgHom`. -/]
theorem compRightAlgHomOfDiscrete_coe (φ : G →ₜ* H) :
    compRightAlgHomOfDiscrete (φ : G → H) = compRightAlgHom φ :=
  AlgHom.ext fun _ => ext fun _ => by simp

/-- The pullback along the identity map is the identity. -/
@[to_additive (attr := simp) /-- The pullback along the identity map is the identity. -/]
theorem compRightAlgHomOfDiscrete_id :
    compRightAlgHomOfDiscrete (id : G → G) = AlgHom.id ℝ (UCB G) :=
  (compRightAlgHomOfDiscrete_coe (ContinuousMonoidHom.id G)).trans compRightAlgHom_id

/-- Pulling back along `s` and then along `r` collapses to pulling back along `s ∘ r`. -/
@[to_additive (attr := simp)
  /-- Pulling back along `s` and then along `r` collapses to pulling back along `s ∘ r`. -/]
theorem compRightAlgHomOfDiscrete_comp_compRightAlgHomOfDiscrete {K : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [DiscreteTopology H] (s : H → K) (r : G → H) :
    (compRightAlgHomOfDiscrete r).comp (compRightAlgHomOfDiscrete s) =
      compRightAlgHomOfDiscrete (s ∘ r) :=
  AlgHom.ext fun _ => ext fun _ => by simp

/-- The pullback preserves the pointwise order. -/
@[to_additive /-- The pullback preserves the pointwise order. -/]
theorem monotone_compRightAlgHomOfDiscrete (r : G → H) :
    Monotone (compRightAlgHomOfDiscrete r) :=
  fun _ _ h => le_def.2 fun x => le_def.1 h (r x)

/-- The pullback does not increase the supremum norm. -/
@[to_additive /-- The pullback does not increase the supremum norm. -/]
theorem norm_compRightAlgHomOfDiscrete_apply_le (r : G → H) (f : UCB H) :
    ‖compRightAlgHomOfDiscrete r f‖ ≤ ‖f‖ := by
  rw [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm, coe_compRightAlgHomOfDiscrete]
  exact (f : H →ᵇ ℝ).norm_compContinuous_le _

/-- If `r (φ h * x) = h * r x` for a homomorphism `φ : H →* G`, then the pullback along `r`
intertwines left translation by `h` with left translation by `φ h`. -/
theorem compRightAlgHomOfDiscrete_leftTranslation (φ : H →* G) {r : G → H}
    (hr : ∀ h x, r (φ h * x) = h * r x) (h : H) (f : UCB H) :
    compRightAlgHomOfDiscrete r (leftTranslation h f) =
      leftTranslation (φ h) (compRightAlgHomOfDiscrete r f) := by
  ext x
  simp [← map_inv, hr]

end CompRight

end UCB

namespace AddUCB

variable {A : Type*} [AddGroup A] [TopologicalSpace A] [DiscreteTopology A]

-- `UCB.leftTranslation` and `UCB.rightTranslation` are `MonoidHom`s, so `@[to_additive]` cannot
-- generate these translation intertwining lemmas directly.

/-- The inverse discrete identification intertwines left translation. -/
@[simp]
theorem discreteAlgEquiv_symm_compContinuous_addLeft (a : A) (f : A →ᵇ ℝ) :
    (discreteAlgEquiv A).symm (f.compContinuous (ContinuousMap.addLeft (-a))) =
      leftTranslation a ((discreteAlgEquiv A).symm f) := by
  ext x
  simp

/-- The inverse discrete identification intertwines right translation. -/
@[simp]
theorem discreteAlgEquiv_symm_compContinuous_addRight (a : A) (f : A →ᵇ ℝ) :
    (discreteAlgEquiv A).symm (f.compContinuous (ContinuousMap.addRight a)) =
      rightTranslation a ((discreteAlgEquiv A).symm f) := by
  ext x
  simp

/-- If `r (φ b + x) = b + r x` for an additive homomorphism `φ : B →+ A`, then the pullback
along `r` intertwines left translation by `b` with left translation by `φ b`. -/
theorem compRightAlgHomOfDiscrete_leftTranslation {B : Type*} [AddGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] (φ : B →+ A) {r : A → B}
    (hr : ∀ b x, r (φ b + x) = b + r x) (b : B) (f : AddUCB B) :
    compRightAlgHomOfDiscrete r (leftTranslation b f) =
      leftTranslation (φ b) (compRightAlgHomOfDiscrete r f) := by
  ext x
  simp [← map_neg, hr]

end AddUCB

end TauCeti
