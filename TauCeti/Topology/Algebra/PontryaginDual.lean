/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Polish
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.ContinuousMap.Precomp
import TauCeti.Topology.Circle.Arc

/-!
# Topology of Pontryagin duals

Multiplication and inversion of characters are pointwise, as recorded by
`PontryaginDual.mul_apply` and `PontryaginDual.inv_apply`. The characters mapping a compact set
into an open subset of the circle form a subbasic open set of the dual
(`PontryaginDual.isOpen_setOfPred_mapsTo`).

The Pontryagin dual of a second-countable locally compact monoid is Polish. For locally compact
abelian groups this ensures that finite Borel measures on the dual are tight and determined by
their Fourier–Stieltjes transforms.

A continuous character of the discrete group `ℤ` is determined by its value at `1`, which may be
any point of the unit circle. This file packages that correspondence as an isomorphism of
topological groups between the unit circle and the Pontryagin dual of `ℤ`. It lets statements
about the dual of `ℤ`, such as Fourier–Stieltjes transforms of measures on it, be read on the
concrete unit circle, where a character becomes the monomial `z ↦ zⁿ`.

For a subgroup of a topological group, `Subgroup.pontryaginAnnihilator` is the kernel
of restriction to that subgroup via Mathlib's `PontryaginDual.map`. The lemma
`Subgroup.mem_pontryaginAnnihilator` characterizes membership by evaluation. Since the half
circle `Circle.centeredArc (π / 2)` contains no nontrivial subgroup of the circle, the
annihilator consists of the characters mapping the subgroup into that arc, so the annihilator of a
compact subgroup is open (`Subgroup.isOpen_pontryaginAnnihilator`).

## Main definitions

* `TauCeti.circleEquivPontryaginDualInt`: the point `z` of the unit circle corresponds to the
  character `n ↦ zⁿ` of `ℤ`.

## References

* W. Rudin, *Fourier Analysis on Groups*, Interscience (1962), §1.2 (the dual group).
-/

public section

noncomputable section

namespace PontryaginDual

variable {A : Type*} [Monoid A] [TopologicalSpace A]

/-- A homomorphism that lifts every compact set exactly induces the compact-open topology
on the dual through character precomposition. -/
theorem isInducing_map_of_compact_lifting {B : Type*} [Monoid B] [TopologicalSpace B]
    (q : A →ₜ* B)
    (hq : ∀ K : Set B, IsCompact K → ∃ L : Set A, IsCompact L ∧ q '' L = K) :
    Topology.IsInducing (PontryaginDual.map q) := by
  apply Topology.IsInducing.of_comp (f := PontryaginDual.map q)
    (g := ContinuousMonoidHom.toContinuousMap) (PontryaginDual.map q).continuous
    (ContinuousMonoidHom.isInducing_toContinuousMap A Circle).continuous
  change Topology.IsInducing
    (fun χ : B →ₜ* Circle => χ.toContinuousMap.comp q.toContinuousMap)
  exact (ContinuousMap.isInducing_precomp_of_compact_lifting
    (X := Circle) q.toContinuousMap hq).comp
    (ContinuousMonoidHom.isInducing_toContinuousMap B Circle)

/-- Multiplication of characters is pointwise. -/
@[simp]
theorem mul_apply (χ ψ : PontryaginDual A) (a : A) : (χ * ψ) a = χ a * ψ a := (rfl)

/-- Inversion of characters is pointwise. -/
@[simp]
theorem inv_apply (χ : PontryaginDual A) (a : A) : χ⁻¹ a = (χ a)⁻¹ := (rfl)

open Filter Set Topology in
/-- The characters mapping a compact set into an open subset of the circle form an open subset
of the Pontryagin dual. This is a subbasic open set of the compact-open topology. -/
theorem isOpen_setOfPred_mapsTo {K : Set A} (hK : IsCompact K) {U : Set Circle}
    (hU : IsOpen U) : IsOpen {χ : PontryaginDual A | MapsTo χ K U} :=
  (ContinuousMap.isOpen_setOfPred_mapsTo hK hU).preimage
    (ContinuousMonoidHom.isInducing_toContinuousMap A Circle).continuous

open Filter Set Topology in
/-- Characters close enough to the trivial character map a given compact set into a given
neighbourhood of `1` in the circle. -/
theorem eventually_mapsTo_of_mem_nhds_one {K : Set A} (hK : IsCompact K) {V : Set Circle}
    (hV : V ∈ 𝓝 1) : ∀ᶠ χ : PontryaginDual A in 𝓝 1, MapsTo χ K V := by
  obtain ⟨W, hWV, hWo, hW1⟩ := mem_nhds_iff.mp hV
  filter_upwards [(isOpen_setOfPred_mapsTo hK hWo).mem_nhds fun _ _ ↦ hW1] with χ hχ
  exact hχ.mono_right hWV

end PontryaginDual

namespace TauCeti

/-- The Pontryagin dual of a second-countable locally compact monoid is Polish. -/
instance instPolishSpacePontryaginDual {A : Type*} [Monoid A] [TopologicalSpace A]
    [LocallyCompactSpace A] [SecondCountableTopology A] : PolishSpace (PontryaginDual A) :=
  inferInstanceAs (PolishSpace (A →ₜ* Circle))

/-- The unit circle is the Pontryagin dual of `ℤ`: the point `z` corresponds to the character
`n ↦ zⁿ`, and a character corresponds to its value at `1`. -/
def circleEquivPontryaginDualInt : Circle ≃ₜ* PontryaginDual (Multiplicative ℤ) where
  toFun z := (⟨zpowersHom Circle z, continuous_of_discreteTopology⟩ : Multiplicative ℤ →ₜ* Circle)
  invFun χ := χ (Multiplicative.ofAdd 1)
  left_inv z := zpow_one z
  right_inv χ := PontryaginDual.ext fun n ↦
    DFunLike.congr_fun ((zpowersHom Circle).apply_symm_apply χ.toMonoidHom) n
  map_mul' z w := PontryaginDual.ext fun n ↦ mul_zpow z w n.toAdd
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    continuous_prod_of_discrete_right.mpr fun n ↦ continuous_zpow n.toAdd
  continuous_invFun :=
    continuous_eval_const (F := Multiplicative ℤ →ₜ* Circle) (Multiplicative.ofAdd 1)

/-- The character attached to `z` sends `n` to `zⁿ`. -/
@[simp]
theorem circleEquivPontryaginDualInt_apply_apply (z : Circle) (n : Multiplicative ℤ) :
    circleEquivPontryaginDualInt z n = z ^ n.toAdd :=
  (rfl)

/-- The point of the circle attached to a character of `ℤ` is its value at `1`. -/
@[simp]
theorem circleEquivPontryaginDualInt_symm_apply (χ : PontryaginDual (Multiplicative ℤ)) :
    circleEquivPontryaginDualInt.symm χ = χ (Multiplicative.ofAdd 1) :=
  (rfl)

end TauCeti

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The characters of the ambient group that are trivial on a subgroup. -/
def pontryaginAnnihilator (H : Subgroup G) : Subgroup (PontryaginDual G) :=
  (PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype H)).ker

/-- The annihilator is the kernel of restriction to the subgroup. -/
theorem pontryaginAnnihilator_eq_ker (H : Subgroup G) :
    H.pontryaginAnnihilator =
      (PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype H)).ker := (rfl)

/-- Membership in the annihilator means that every element of the subgroup has value one. -/
@[simp]
theorem mem_pontryaginAnnihilator {H : Subgroup G} {χ : PontryaginDual G} :
    χ ∈ H.pontryaginAnnihilator ↔ ∀ x ∈ H, χ x = 1 := by
  rw [pontryaginAnnihilator_eq_ker, MonoidHom.mem_ker]
  constructor
  · intro h x hx
    simpa using DFunLike.congr_fun h (⟨x, hx⟩ : H)
  · intro h
    apply PontryaginDual.ext
    intro x
    simpa using h x x.property

open Set in
/-- A character is trivial on a subgroup exactly when it maps the subgroup into the half
circle, since that arc contains no nontrivial subgroup of the circle. -/
theorem coe_pontryaginAnnihilator_eq_setOf_mapsTo (H : Subgroup G) :
    (H.pontryaginAnnihilator : Set (PontryaginDual G)) =
      {χ : PontryaginDual G | MapsTo χ (H : Set G) (Circle.centeredArc (Real.pi / 2))} := by
  ext χ
  simp only [SetLike.mem_coe, mem_pontryaginAnnihilator, mem_ofPred_eq]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [h x hx]
    exact Circle.one_mem_centeredArc (by positivity)
  · refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
    rw [← map_pow]
    exact h (H.pow_mem hx n)

/-- The annihilator of a compact subgroup is open in the Pontryagin dual. -/
theorem isOpen_pontryaginAnnihilator {H : Subgroup G} (hH : IsCompact (H : Set G)) :
    IsOpen (H.pontryaginAnnihilator : Set (PontryaginDual G)) := by
  rw [coe_pontryaginAnnihilator_eq_setOf_mapsTo]
  exact PontryaginDual.isOpen_setOfPred_mapsTo hH (Circle.isOpen_centeredArc _)

end Subgroup
