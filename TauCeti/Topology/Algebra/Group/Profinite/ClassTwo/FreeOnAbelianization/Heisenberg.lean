/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Topology.Algebra.Group.Heisenberg.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ClassTwo.FreeOnAbelianization.Basic
import TauCeti.Topology.Algebra.Group.DenseRange
import TauCeti.Topology.Algebra.Group.LocallyConstant.AlternatingPairing

/-!
# Heisenberg groups and groups free on their abelianization

Let `R` be a profinite commutative ring in which the integers are dense, such as `ℤ/n` or `ℤ_p`.
The additive group of `R` and the Heisenberg group over `R` are free on their abelianization. The
group `R × R` is not, unless `R` is trivial.

The abelianization of the Heisenberg group is `R × R`, through the projection forgetting the central
coordinate. This projection induces an isomorphism on topological abelianizations but is not
injective, so in `TauCeti.bijective_of_isFreeOnAbelianization` the target has to be assumed free on
its abelianization. For the same reason `R × R` is not free on its abelianization.

For the Heisenberg group the criterion `TauCeti.isFreeOnAbelianization_of_forall_exists_character`
applies: a locally constant alternating pairing `ω` on `R × R` satisfies
`ω ((x, y), (x', y')) = ω ((x y' - x' y, 0), (0, 1))`, and `x y' - x' y` is the central coordinate
of the commutator.

## Main results

* `TauCeti.isFreeOnAbelianization_multiplicative_padicInt`: `ℤ_p` is free on its abelianization.
* `TauCeti.HeisenbergGroup.isFreeOnAbelianization`: the Heisenberg group over a profinite
  commutative ring in which the integers are dense is free on its abelianization, with the special
  cases `TauCeti.HeisenbergGroup.isFreeOnAbelianization_zmod` and
  `TauCeti.HeisenbergGroup.isFreeOnAbelianization_padicInt`.
* `TauCeti.HeisenbergGroup.topologicalAbelianization_map_projXY_bijective`: the projection to
  `R × R` induces a bijection on topological abelianizations.
* `TauCeti.not_isFreeOnAbelianization_multiplicative_prod`: `R × R` is not free on its
  abelianization, for a nontrivial profinite ring `R`.

## References

* P. Koymans, C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. 306 (2024),
  article 31, arXiv:2301.10342, §4.1.
-/

public section

open scoped commutatorElement

namespace TauCeti

/-- The additive group of a profinite ring in which the integers are dense is free on its
abelianization. -/
theorem isFreeOnAbelianization_multiplicative {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R]
    (hR : DenseRange (Int.cast : ℤ → R)) : IsFreeOnAbelianization (Multiplicative R) :=
  isFreeOnAbelianization_of_denseRange_zpow hR.ofAdd_one_zpow

/-- The additive group `ℤ_p` of the `p`-adic integers is free on its abelianization. -/
theorem isFreeOnAbelianization_multiplicative_padicInt (p : ℕ) [Fact p.Prime] :
    IsFreeOnAbelianization (Multiplicative ℤ_[p]) :=
  isFreeOnAbelianization_multiplicative PadicInt.denseRange_intCast

namespace HeisenbergGroup

section Projection

variable {R : Type*} [Ring R] [TopologicalSpace R]

/-- **The projection of the Heisenberg group to its first two coordinates induces a bijection on
topological abelianizations.** As it is not injective, a homomorphism between groups of class at
most two can induce an isomorphism on abelianizations without being one. -/
theorem topologicalAbelianization_map_projXY_bijective [IsTopologicalRing R] [T1Space R] :
    Function.Bijective (TopologicalAbelianization.map (projXY : HeisenbergGroup R →* _)
      continuous_projXY) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun a ha ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    have : T1Space (Multiplicative (R × R)) := inferInstanceAs (T1Space (R × R))
    have hbot : (commutator (Multiplicative (R × R))).topologicalClosure = ⊥ := by
      rw [commutator_eq_bot]
      exact SetLike.coe_injective (by simp [Subgroup.topologicalClosure_coe])
    rw [TopologicalAbelianization.map_mk, QuotientGroup.eq_one_iff, hbot, Subgroup.mem_bot,
      ← MonoidHom.mem_ker, ker_projXY, ← commutator_eq_zAxis] at ha
    exact (QuotientGroup.eq_one_iff a).2 (Subgroup.le_topologicalClosure _ ha)
  · obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨QuotientGroup.mk ⟨b.toAdd.1, b.toAdd.2, 0⟩, by
      rw [TopologicalAbelianization.map_mk, projXY_apply, Prod.mk.eta, ofAdd_toAdd]⟩

end Projection

section Free

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The homomorphism from the additive group of `R` to the abelianization of the Heisenberg group,
given by the first coordinate axis. -/
private def abXAxis : Multiplicative R →* TopologicalAbelianization (HeisenbergGroup R) :=
  (QuotientGroup.mk' _).comp <| .mk' (fun r ↦ ⟨r.toAdd, 0, 0⟩) fun r s ↦ by ext <;> simp

/-- The homomorphism from the additive group of `R` to the abelianization of the Heisenberg group,
given by the second coordinate axis. -/
private def abYAxis : Multiplicative R →* TopologicalAbelianization (HeisenbergGroup R) :=
  (QuotientGroup.mk' _).comp <| .mk' (fun r ↦ ⟨0, r.toAdd, 0⟩) fun r s ↦ by ext <;> simp

private theorem continuous_abXAxis : Continuous (abXAxis (R := R)) :=
  QuotientGroup.continuous_mk.comp <|
    continuous_iff.2 ⟨continuous_toAdd, continuous_const, continuous_const⟩

private theorem continuous_abYAxis : Continuous (abYAxis (R := R)) :=
  QuotientGroup.continuous_mk.comp <|
    continuous_iff.2 ⟨continuous_const, continuous_toAdd, continuous_const⟩

/-- The class of an element of the Heisenberg group is the product of the classes of its first two
coordinates. -/
private theorem mk_eq_abXAxis_mul_abYAxis (a : HeisenbergGroup R) :
    (QuotientGroup.mk a : TopologicalAbelianization (HeisenbergGroup R)) =
      abXAxis (.ofAdd a.x) * abYAxis (.ofAdd a.y) := by
  refine QuotientGroup.eq.2 (Subgroup.le_topologicalClosure _ ?_)
  rw [commutator_eq_zAxis, mem_zAxis_iff]
  simp

variable {M : Type*} [CommGroup M]
  {ω : TopologicalAbelianization (HeisenbergGroup R) →*
    TopologicalAbelianization (HeisenbergGroup R) →* M}

/-- If the integers are dense in `R`, a locally constant pairing of the two coordinate axes depends
on the product of the coordinates only. -/
private theorem pairing_abXAxis_abYAxis (hR : DenseRange (Int.cast : ℤ → R))
    (hω : IsLocallyConstant fun p : _ × _ ↦ ω p.1 p.2) (x y : R) :
    ω (abXAxis (.ofAdd x)) (abYAxis (.ofAdd y)) =
      ω (abXAxis (.ofAdd (x * y))) (abYAxis (.ofAdd 1)) := by
  have hl : IsLocallyConstant fun y : R ↦ ω (abXAxis (.ofAdd x)) (abYAxis (.ofAdd y)) :=
    hω.comp_continuous (continuous_const.prodMk (continuous_abYAxis.comp continuous_ofAdd))
  have hr : IsLocallyConstant fun y : R ↦ ω (abXAxis (.ofAdd (x * y))) (abYAxis (.ofAdd 1)) :=
    hω.comp_continuous (.prodMk (continuous_abXAxis.comp
      (continuous_ofAdd.comp (continuous_const_mul x))) continuous_const)
  -- Both sides agree for `y` an integer, so on a dense set.
  have hint (n : ℤ) : ω (abXAxis (.ofAdd x)) (abYAxis (.ofAdd (n : R))) /
      ω (abXAxis (.ofAdd (x * n))) (abYAxis (.ofAdd 1)) = 1 := by
    rw [← zsmul_one n, mul_smul_comm, mul_one, ofAdd_zsmul, ofAdd_zsmul]
    simp only [map_zpow, pow_apply, div_self']
  have huniv := hR.closure_range.symm.trans_subset <|
    ((hl.div hr).isClosed_fiber 1).closure_subset_iff.2 (Set.range_subset_iff.2 hint)
  exact div_eq_one.1 (huniv (Set.mem_univ y))

/-- If the integers are dense in `R`, a locally constant alternating pairing is trivial on the image
of the additive group of `R`. -/
private theorem pairing_apply_apply (hR : DenseRange (Int.cast : ℤ → R))
    (hω : IsLocallyConstant fun p : _ × _ ↦ ω p.1 p.2) (halt : ∀ x, ω x x = 1)
    {f : Multiplicative R →* TopologicalAbelianization (HeisenbergGroup R)} (hf : Continuous f)
    (r s : Multiplicative R) : ω (f r) (f s) = 1 := by
  have h := ((ω.comp f).compl₂ f).eq_one_of_apply_self_eq_one_of_denseRange_zpow
    (hω.comp_continuous (hf.prodMap hf)) (fun _ ↦ halt _) hR.ofAdd_one_zpow
  simpa using DFunLike.congr_fun (DFunLike.congr_fun h r) s

/-- The commutator formula for a locally constant alternating pairing on the abelianization of the
Heisenberg group, if the integers are dense in `R`. -/
private theorem pairing_mk_mk (hR : DenseRange (Int.cast : ℤ → R))
    (hω : IsLocallyConstant fun p : _ × _ ↦ ω p.1 p.2) (halt : ∀ x, ω x x = 1)
    (a b : HeisenbergGroup R) :
    ω (QuotientGroup.mk a) (QuotientGroup.mk b) =
      ω (abXAxis (.ofAdd (a.x * b.y - b.x * a.y))) (abYAxis (.ofAdd 1)) := by
  have hskew (u v) : ω v u = (ω u v)⁻¹ := by
    have h := halt (u * v)
    rw [map_mul, map_mul, mul_apply, mul_apply, halt, halt, one_mul, mul_one] at h
    exact eq_inv_of_mul_eq_one_left h
  -- Only the products of different coordinates contribute.
  have hexpand : ω (QuotientGroup.mk a) (QuotientGroup.mk b) =
      ω (abXAxis (.ofAdd a.x)) (abYAxis (.ofAdd b.y)) *
        (ω (abXAxis (.ofAdd b.x)) (abYAxis (.ofAdd a.y)))⁻¹ := by
    rw [mk_eq_abXAxis_mul_abYAxis a, mk_eq_abXAxis_mul_abYAxis b, ← hskew]
    simp only [map_mul, mul_apply, pairing_apply_apply hR hω halt continuous_abXAxis,
      pairing_apply_apply hR hω halt continuous_abYAxis, one_mul, mul_one]
    exact mul_comm _ _
  rw [hexpand, pairing_abXAxis_abYAxis hR hω a.x, pairing_abXAxis_abYAxis hR hω b.x,
    ← div_eq_mul_inv, ofAdd_sub, map_div, map_div, div_apply]

/-- **The Heisenberg group is free on its abelianization**, over a profinite commutative ring in
which the integers are dense. -/
theorem isFreeOnAbelianization [CompactSpace R] [TotallyDisconnectedSpace R]
    (hR : DenseRange (Int.cast : ℤ → R)) : IsFreeOnAbelianization (HeisenbergGroup R) := by
  have hN : (commutator (HeisenbergGroup R)).topologicalClosure ≤ zAxis :=
    Subgroup.topologicalClosure_minimal _ commutator_eq_zAxis.le isClosed_zAxis
  refine isFreeOnAbelianization_of_forall_exists_character
    (commutator_eq_zAxis.trans_le zAxis_le_center) fun ω hω halt ↦ ?_
  -- The character is `(0, 0, z) ↦ ω ((z, 0), (0, 1))`.
  let χ : (commutator (HeisenbergGroup R)).topologicalClosure →*
      Multiplicative (AddCircle (1 : ℚ)) :=
    .mk' (fun n ↦ ω (abXAxis (.ofAdd n.val.z)) (abYAxis (.ofAdd 1))) fun m n ↦ by
      rw [Subgroup.coe_mul, mul_z, (mem_zAxis_iff.1 (hN m.property)).1, zero_mul, add_zero,
        ofAdd_add, map_mul, map_mul, mul_apply]
  have hχ : IsLocallyConstant χ := hω.comp_continuous <| .prodMk (continuous_abXAxis.comp
    (continuous_ofAdd.comp (continuous_z.comp continuous_subtypeVal))) continuous_const
  refine ⟨χ, hχ.isOpen_fiber 1, fun a b hab ↦ ?_⟩
  rw [pairing_mk_mk hR hω halt]
  simp only [χ, MonoidHom.mk'_apply, commutatorElement_eq]

/-- The Heisenberg group over `ℤ/n` is free on its abelianization. For `n` a prime number `ℓ` this
is the Heisenberg group of order `ℓ³`. -/
theorem isFreeOnAbelianization_zmod (n : ℕ) [NeZero n] :
    IsFreeOnAbelianization (HeisenbergGroup (ZMod n)) :=
  isFreeOnAbelianization ZMod.intCast_surjective.denseRange

/-- The Heisenberg group over the `p`-adic integers is free on its abelianization. -/
theorem isFreeOnAbelianization_padicInt (p : ℕ) [Fact p.Prime] :
    IsFreeOnAbelianization (HeisenbergGroup ℤ_[p]) :=
  isFreeOnAbelianization PadicInt.denseRange_intCast

end Free

end HeisenbergGroup

/-- **The additive group `R × R` is not free on its abelianization**, for a nontrivial profinite
ring `R`, such as `ℤ/ℓ` or `ℤ_p`: the projection from the Heisenberg group over `R` induces a
bijection on topological abelianizations but is not injective. -/
theorem not_isFreeOnAbelianization_multiplicative_prod (R : Type*) [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R] [Nontrivial R] :
    ¬ IsFreeOnAbelianization (Multiplicative (R × R)) := fun h ↦
  HeisenbergGroup.not_injective_projXY <| injective_of_isFreeOnAbelianization
    (HeisenbergGroup.commutator_eq_zAxis.trans_le HeisenbergGroup.zAxis_le_center) h
    ⟨HeisenbergGroup.projXY, HeisenbergGroup.continuous_projXY⟩
    HeisenbergGroup.topologicalAbelianization_map_projXY_bijective

end TauCeti
