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
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Circle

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

The degree is a homomorphism `Circle.homeomorphDegree : (S¹ ≃ₜ S¹) →* ℤˣ`, by multiplicativity
of the degree (`ContinuousMap.circleDegree_comp`), onto because the reflection `z ↦ z⁻¹` has
degree `-1`. Its kernel is `Homeo₀(S¹)`, so `Mod^±(S¹) ≃* ℤˣ`
(`Circle.ambientMappingClassGroupMulEquivUnits`) and `Mod^±(S¹)` has two elements, the classes of
the identity and of the reflection.

## Main results

* `Circle.mem_ambientIsotopicToIdSubgroup_of_circleDegree_eq_one`: a homeomorphism of degree `1`
  is ambient isotopic to the identity.
* `Circle.mem_ambientIsotopicToIdSubgroup_iff`: `Homeo₀(S¹)` consists of the homeomorphisms of
  degree `1`.
* `Circle.homeomorphDegree`: the degree as a homomorphism `(S¹ ≃ₜ S¹) →* ℤˣ`, with kernel
  `Homeo₀(S¹)` (`Circle.ker_homeomorphDegree`).
* `Circle.ambientMappingClassGroupMulEquivUnits`: `Mod^±(S¹) ≃* ℤˣ`.
* `Circle.natCard_ambientMappingClassGroup`: `Mod^±(S¹)` has two elements.
* `Circle.eq_one_or_eq_mk_inv`: every ambient mapping class of the circle is the identity or the
  class of the reflection.
-/

public section

noncomputable section

open Function Real TauCeti unitInterval

namespace Circle

/-- A circle map whose lift is strictly increasing and moves by `2π` under a full turn is
injective: two points with the same image have lifts in one fundamental interval with the same
value up to a full turn, hence equal. -/
private theorem injective_of_strictMono {g : Circle → Circle} {h : ℝ → ℝ} (hmono : StrictMono h)
    (hper : ∀ θ, h (θ + 2 * π) = h θ + 2 * π) (hg : ∀ θ, g (exp θ) = exp (h θ)) :
    Injective g := by
  intro z w hzw
  obtain ⟨a, rfl⟩ := exp_surjective z
  obtain ⟨b, rfl⟩ := exp_surjective w
  -- move `b` into the fundamental interval `[a, a + 2π)` without changing `exp b`
  set b' := toIcoMod two_pi_pos a b with hb'
  have hexp : exp b' = exp b := by
    rw [hb', ← self_sub_toIcoDiv_zsmul]
    exact periodic_exp.sub_zsmul_eq _
  have hmem := toIcoMod_mem_Ico two_pi_pos a b
  rw [← hb'] at hmem
  obtain ⟨m, hm⟩ := exp_eq_exp.1 (by rw [← hg, ← hg, hzw, ← hexp] : exp (h a) = exp (h b'))
  -- `h b' - h a` lies in `[0, 2π)` and is a multiple of `2π`, so it vanishes
  have h₁ : h a ≤ h b' := hmono.monotone hmem.1
  have h₂ : h b' < h a + 2 * π := by rw [← hper]; exact hmono hmem.2
  have hm₁ : (m : ℝ) ≤ 0 := by nlinarith [pi_pos]
  have hm₂ : (-1 : ℝ) < m := by nlinarith [pi_pos]
  have hm0 : m = 0 := by
    have : m ≤ 0 := by exact_mod_cast hm₁
    have : -1 < m := by exact_mod_cast hm₂
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  rw [hmono.injective hm, hexp]

/-- **Homeomorphisms of degree `1` are ambient isotopic to the identity.** The straight-line
homotopy between the identity of `ℝ` and a lift of `f` descends to an isotopy of the circle, which
is ambient by compactness and invariance of domain. -/
theorem mem_ambientIsotopicToIdSubgroup_of_circleDegree_eq_one (f : Circle ≃ₜ Circle)
    (hd : (f : C(Circle, Circle)).circleDegree = 1) : f ∈ ambientIsotopicToIdSubgroup Circle := by
  obtain ⟨F, hF, hFf⟩ := exists_lift_continuousMap (f : C(Circle, Circle))
  have hmono := strictMono_lift f.injective hd hF hFf
  have hper : ∀ θ, F (θ + 2 * π) = F θ + 2 * π := fun θ ↦ by
    rw [lift_add_two_pi hF hFf, hd, Int.cast_one, one_mul]
  -- `θ ↦ F θ - θ` is `2π`-periodic, so it descends to a function `u` on the circle
  have hq : Topology.IsQuotientMap exp := isCoveringMap_exp.isQuotientMap exp_surjective
  let g : C(ℝ, ℝ) := ⟨fun θ ↦ F θ - θ, by fun_prop⟩
  have hfac : FactorsThrough g exp := fun a b hab ↦ by
    obtain ⟨m, rfl⟩ := exp_eq_exp.1 hab
    have := lift_add_int_mul_two_pi hF hFf b m
    rw [hd, Int.cast_one, one_mul] at this
    simp only [g, ContinuousMap.coe_mk, this]
    ring
  let u : C(Circle, ℝ) := hq.lift g hfac
  have hu : ∀ θ, u (exp θ) = F θ - θ := fun θ ↦ DFunLike.congr_fun (hq.lift_comp g hfac) θ
  -- the slices `z ↦ z · exp (t · u z)` lift to `θ ↦ θ + t (F θ - θ)`
  have hslice : ∀ (t : I) θ, exp θ * exp (t * u (exp θ)) = exp (θ + t * (F θ - θ)) :=
    fun t θ ↦ by rw [hu, exp_add]
  have hinj : ∀ t : I, Injective fun z : Circle ↦ z * exp (t * u z) := fun t ↦ by
    refine injective_of_strictMono (h := fun θ ↦ θ + t * (F θ - θ)) (fun a b hab ↦ ?_)
      (fun θ ↦ by simp only [hper]; ring) fun θ ↦ hslice t θ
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

/-- The **degree of a homeomorphism** of the circle, as a homomorphism to the units `{±1}` of `ℤ`
(`Homeomorph.circleDegree_eq_one_or_eq_neg_one`, `ContinuousMap.circleDegree_comp`). -/
def homeomorphDegree : (Circle ≃ₜ Circle) →* ℤˣ where
  toFun f := (Int.isUnit_iff.2 (Homeomorph.circleDegree_eq_one_or_eq_neg_one f)).unit
  map_one' := Units.ext ContinuousMap.circleDegree_id
  map_mul' f g := Units.ext <| ContinuousMap.circleDegree_comp (f : C(Circle, Circle)) g

@[simp]
theorem coe_homeomorphDegree (f : Circle ≃ₜ Circle) :
    (homeomorphDegree f : ℤ) = (f : C(Circle, Circle)).circleDegree :=
  (rfl)

/-- The kernel of the degree is `Homeo₀(S¹)`. -/
theorem ker_homeomorphDegree : homeomorphDegree.ker = ambientIsotopicToIdSubgroup Circle := by
  ext f
  rw [MonoidHom.mem_ker, mem_ambientIsotopicToIdSubgroup_iff, ← coe_homeomorphDegree,
    Units.val_eq_one]

/-- The reflection `z ↦ z⁻¹` has degree `-1`. -/
@[simp]
theorem homeomorphDegree_inv : homeomorphDegree (Homeomorph.inv Circle) = -1 :=
  Units.ext ContinuousMap.circleDegree_inv

/-- Every unit of `ℤ` is the degree of a homeomorphism of the circle. -/
theorem homeomorphDegree_surjective : Surjective homeomorphDegree := fun u ↦ by
  obtain rfl | rfl := Int.units_eq_one_or u
  exacts [⟨1, map_one _⟩, ⟨_, homeomorphDegree_inv⟩]

/-- **`Mod^±(S¹) ≃* ℤˣ`**: the degree identifies the ambient mapping class group of the circle
with the units of `ℤ`. -/
def ambientMappingClassGroupMulEquivUnits : AmbientMappingClassGroup Circle ≃* ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq ker_homeomorphDegree.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ homeomorphDegree_surjective)

@[simp]
theorem ambientMappingClassGroupMulEquivUnits_mk (f : Circle ≃ₜ Circle) :
    ambientMappingClassGroupMulEquivUnits (QuotientGroup.mk f) = homeomorphDegree f :=
  (rfl)

/-- **`Mod^±(S¹)` has two elements.** -/
theorem natCard_ambientMappingClassGroup : Nat.card (AmbientMappingClassGroup Circle) = 2 := by
  rw [Nat.card_congr ambientMappingClassGroupMulEquivUnits.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

/-- Every ambient mapping class of the circle is the identity or the class of the reflection. -/
theorem eq_one_or_eq_mk_inv (a : AmbientMappingClassGroup Circle) :
    a = 1 ∨ a = QuotientGroup.mk (Homeomorph.inv Circle) := by
  obtain h | h := Int.units_eq_one_or (ambientMappingClassGroupMulEquivUnits a)
  · exact .inl (ambientMappingClassGroupMulEquivUnits.injective (by rw [h, map_one]))
  · exact .inr (ambientMappingClassGroupMulEquivUnits.injective (by
      rw [h, ambientMappingClassGroupMulEquivUnits_mk, homeomorphDegree_inv]))

end Circle
