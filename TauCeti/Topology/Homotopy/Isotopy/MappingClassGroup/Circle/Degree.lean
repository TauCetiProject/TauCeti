/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Topology.Circle.Lift
public import TauCeti.Topology.Homotopy.Isotopy.Compact
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Circle.Basic
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.CompactManifold

import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# The ambient mapping class group of the circle

A homeomorphism `f` of the unit circle of degree `1` lifts through `Circle.exp` to a strictly
increasing `F : ℝ → ℝ` with `F (θ + 2π) = F θ + 2π` (`Circle.strictMono_lift`). The straight-line
homotopy `(1 - t) θ + t F θ` of lifts descends to the circle as `z ↦ z · exp (t · u z)`, where
`u (exp θ) = F θ - θ`, and each of its slices is injective. So it is an isotopy from the identity
to `f`, which is ambient because the circle is a compact connected manifold
(`TauCeti.isotopic_iff_ambientIsotopic`). Together with the converse, that elements of
`Homeo₀(S¹)` have degree `1`, this identifies `Homeo₀(S¹)` with the homeomorphisms of degree `1`
(`Circle.mem_ambientIsotopicToIdSubgroup_iff`).

The degree homomorphism `Circle.homeomorphDegree : (S¹ ≃ₜ S¹) →* ℤˣ` is onto, because the
reflection `z ↦ z⁻¹` has degree `-1`. Its kernel is `Homeo₀(S¹)`, so `Mod^±(S¹) ≃* ℤˣ`
(`Circle.ambientMappingClassGroupMulEquivUnits`) and `Mod^±(S¹)` has two elements, the classes of
the identity and of the reflection.

## Main results

* `Circle.mem_ambientIsotopicToIdSubgroup_of_circleDegree_eq_one`: a homeomorphism of degree `1`
  is ambient isotopic to the identity.
* `Circle.mem_ambientIsotopicToIdSubgroup_iff`: `Homeo₀(S¹)` consists of the homeomorphisms of
  degree `1`.
* `Circle.ker_homeomorphDegree`: the degree homomorphism `(S¹ ≃ₜ S¹) →* ℤˣ` has kernel
  `Homeo₀(S¹)`.
* `Circle.ambientMappingClassGroupMulEquivUnits`: `Mod^±(S¹) ≃* ℤˣ`.
* `Circle.natCard_ambientMappingClassGroup`: `Mod^±(S¹)` has two elements.
* `Circle.natCard_mappingClassGroupFull`: the full mapping class group of the circle has two
  elements.
* `Circle.eq_one_or_eq_mk_inv`: every ambient mapping class of the circle is the identity or the
  class of the reflection.
-/

public section

noncomputable section

open Function Real TauCeti unitInterval

namespace Circle

/-- **Homeomorphisms of degree `1` are ambient isotopic to the identity.** The straight-line
homotopy between the identity of `ℝ` and a lift of `f` descends to an isotopy of the circle, which
is ambient by compactness and invariance of domain. -/
theorem mem_ambientIsotopicToIdSubgroup_of_circleDegree_eq_one (f : Circle ≃ₜ Circle)
    (hd : (f : C(Circle, Circle)).circleDegree = 1) : f ∈ ambientIsotopicToIdSubgroup Circle := by
  obtain ⟨F, hF, hFf⟩ := exists_lift_continuousMap (f : C(Circle, Circle))
  have hmono := strictMono_lift hd hF hFf
  have hper := lift_add_two_pi_of_circleDegree_eq_one hd hF hFf
  -- `θ ↦ F θ - θ` is `2π`-periodic, so it descends to a function `u` on the circle
  have hq : Topology.IsQuotientMap exp := isCoveringMap_exp.isQuotientMap exp_surjective
  let g : C(ℝ, ℝ) := ⟨fun θ ↦ F θ - θ, by fun_prop⟩
  have hfac : FactorsThrough g exp := fun a b hab ↦ by
    obtain ⟨m, rfl⟩ := exp_eq_exp.1 hab
    exact (AddCircle.periodic_sub_of_lift hper).int_mul m b
  let u : C(Circle, ℝ) := hq.lift g hfac
  have hu : ∀ θ, u (exp θ) = F θ - θ := fun θ ↦ DFunLike.congr_fun (hq.lift_comp g hfac) θ
  -- the slices `z ↦ z · exp (t · u z)` lift to `θ ↦ θ + t (F θ - θ)`
  have hslice : ∀ (t : I) θ, exp θ * exp (t * u (exp θ)) = exp (θ + t * (F θ - θ)) :=
    fun t θ ↦ by rw [hu, exp_add]
  have hinj : ∀ t : I, Injective fun z : Circle ↦ z * exp (t * u z) := fun t ↦ by
    refine (bijective_of_strictMono_lift (G := fun θ ↦ θ + t * (F θ - θ)) (fun a b hab ↦ ?_)
      (by fun_prop) (AddCircle.add_mul_sub_add_period hper t) fun θ ↦ (hslice t θ).symm).1
    have hFab := hmono hab
    obtain ⟨ht₀, ht₁⟩ := t.property
    rcases ht₁.lt_or_eq with ht | ht
    · nlinarith
    · simp only [ht, one_mul]
      linarith
  let Φ : Isotopy ((Homeomorph.refl Circle : Circle ≃ₜ Circle) : C(Circle, Circle))
      (f : C(Circle, Circle)) :=
    { toFun := fun p ↦ p.2 * exp (p.1 * u p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ by simp
      map_one_left := fun z ↦ by
        obtain ⟨θ, rfl⟩ := exp_surjective z
        simp only [Set.Icc.coe_one, one_mul, hu, ← exp_add, add_sub_cancel, hFf,
          ContinuousMap.coe_ofClass]
      prop' := fun t ↦ (Continuous.isClosedEmbedding (by fun_prop) (hinj t)).isEmbedding }
  obtain ⟨Ψ, hΨ⟩ := ambientIsotopic_def.1
    ((isotopic_iff_ambientIsotopic (E := EuclideanSpace ℝ (Fin 1)) (Homeomorph.refl Circle)
      (f : C(Circle, Circle))).1 (Isotopic.of_isotopy Φ))
  exact mem_ambientIsotopicToIdSubgroup.2 ⟨Ψ, Homeomorph.ext fun z ↦ by
    simpa [AmbientIsotopy.finalHomeomorph_apply] using DFunLike.congr_fun hΨ z⟩

/-- **`Homeo₀(S¹)` is the group of homeomorphisms of degree `1`.** -/
theorem mem_ambientIsotopicToIdSubgroup_iff (f : Circle ≃ₜ Circle) :
    f ∈ ambientIsotopicToIdSubgroup Circle ↔ (f : C(Circle, Circle)).circleDegree = 1 :=
  ⟨circleDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup,
    mem_ambientIsotopicToIdSubgroup_of_circleDegree_eq_one f⟩

/-- The kernel of the degree is `Homeo₀(S¹)`. -/
theorem ker_homeomorphDegree : homeomorphDegree.ker = ambientIsotopicToIdSubgroup Circle := by
  ext f
  rw [MonoidHom.mem_ker, mem_ambientIsotopicToIdSubgroup_iff, ← coe_homeomorphDegree,
    Units.val_eq_one]

/-- The reflection `z ↦ z⁻¹` has degree `-1`. -/
@[simp]
theorem homeomorphDegree_homeomorphInv : homeomorphDegree (Homeomorph.inv Circle) = -1 :=
  Units.ext <| (coe_homeomorphDegree _).trans ContinuousMap.circleDegree_inv

/-- Every unit of `ℤ` is the degree of a homeomorphism of the circle. -/
theorem homeomorphDegree_surjective : Surjective homeomorphDegree := fun u ↦ by
  obtain rfl | rfl := Int.units_eq_one_or u
  exacts [⟨1, map_one _⟩, ⟨_, homeomorphDegree_homeomorphInv⟩]

/-- **`Mod^±(S¹) ≃* ℤˣ`**: the degree identifies the ambient mapping class group of the circle
with the units of `ℤ`. -/
def ambientMappingClassGroupMulEquivUnits : AmbientMappingClassGroup Circle ≃* ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq ker_homeomorphDegree.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ homeomorphDegree_surjective)

@[simp]
theorem ambientMappingClassGroupMulEquivUnits_mk (f : Circle ≃ₜ Circle) :
    ambientMappingClassGroupMulEquivUnits (QuotientGroup.mk f) = homeomorphDegree f := by
  rw [ambientMappingClassGroupMulEquivUnits, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk]

/-- **`Mod^±(S¹)` has two elements.** -/
theorem natCard_ambientMappingClassGroup : Nat.card (AmbientMappingClassGroup Circle) = 2 := by
  rw [Nat.card_congr ambientMappingClassGroupMulEquivUnits.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

/-- **The full mapping class group of the circle has two elements**: isotopy classes of
homeomorphisms of the circle are its ambient mapping classes. -/
theorem natCard_mappingClassGroupFull : Nat.card (MappingClassGroupFull Circle) = 2 := by
  rw [← Nat.card_congr (ambientMappingClassGroupEquivMappingClassGroupFull Circle
    (EuclideanSpace ℝ (Fin 1))).toEquiv, natCard_ambientMappingClassGroup]

/-- Every ambient mapping class of the circle is the identity or the class of the reflection. -/
theorem eq_one_or_eq_mk_inv (a : AmbientMappingClassGroup Circle) :
    a = 1 ∨ a = QuotientGroup.mk (Homeomorph.inv Circle) := by
  obtain h | h := Int.units_eq_one_or (ambientMappingClassGroupMulEquivUnits a)
  · exact .inl (ambientMappingClassGroupMulEquivUnits.injective (by rw [h, map_one]))
  · exact .inr (ambientMappingClassGroupMulEquivUnits.injective (by
      rw [h, ambientMappingClassGroupMulEquivUnits_mk, homeomorphDegree_homeomorphInv]))

end Circle
