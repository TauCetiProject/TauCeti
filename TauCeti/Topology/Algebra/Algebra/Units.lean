/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.Algebra.Algebra.Subalgebra.Units
import TauCeti.Topology.Algebra.Field
import TauCeti.Topology.Algebra.Group.Units.CompactQuotient
import TauCeti.Topology.Algebra.IsOpenUnits
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Instances.Matrix

/-!
# Units of finite algebras with the module topology

Let `D` be a finite algebra, not necessarily commutative, over a commutative topological ring `R`,
with its `R`-module topology. If `R` has open units, then so does `D`: in a presentation `Rⁿ → D` of
the module, multiplication by an element close to `1` lifts to a matrix close to `1`, which is
invertible.

If `D` is a finite-dimensional division algebra over a locally compact Hausdorff topological field
`K` with continuous inversion, and `t` is a unit of `K` with `t ^ n → 0`, then `Dˣ` is compact
modulo the powers of the scalar `t`.

Every subalgebra `E` of a finite-dimensional algebra over a topological field with open units has
open units for the subspace topology, and the group of the units of the algebra that lie in `E` with
their inverse is openly embedded in `E`. If the field is Hausdorff, this group is closed in the
group of units of the algebra.

## Main results

* `IsModuleTopology.isOpenUnits`: a finite algebra over a commutative ring with open units has open
  units.
* `IsModuleTopology.compactSpace_units_quotient_zpowers`: `Dˣ ⧸ t ^ ℤ` is compact for a
  finite-dimensional division algebra `D` over such a field and a unit `t` with `t ^ n → 0`.
* `Subalgebra.isOpenUnits`, `Subalgebra.isOpenEmbedding_unitsHom`: over a field with open units, a
  subalgebra of a finite-dimensional algebra has open units, and its group of units is openly
  embedded in it.
* `Subalgebra.isClosed_units`: over a Hausdorff field, the group of units of the subalgebra is
  closed in that of the algebra.
-/

public section

open Topology

namespace IsModuleTopology

/-- **A finite algebra over a commutative ring with open units has open units**, for the module
topology. The algebra need not be commutative. -/
theorem isOpenUnits (R D : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsOpenUnits R] [Ring D] [Algebra R D] [Module.Finite R D] [TopologicalSpace D]
    [IsModuleTopology R D] : IsOpenUnits D := by
  have := isTopologicalRing R D
  -- Present `D` as a quotient `π` of `Rⁿ`, and lift its multiplication to `B : Rⁿ → End(Rⁿ)`.
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R D
  obtain ⟨B, hB⟩ := Module.projective_lifting_property (π.compRight R (M := Fin n → R))
    ((LinearMap.lcomp R D π).comp ((LinearMap.mul R D).comp π)) fun f ↦
      Module.projective_lifting_property π f hπ
  replace hB (c v : Fin n → R) : π (B c v) = π c * π v :=
    LinearMap.congr_fun (LinearMap.congr_fun hB c) v
  obtain ⟨e, he⟩ := hπ 1
  -- The matrix `N c` lifts the multiplication by `π c`, and `N e = 1`.
  let N (c : Fin n → R) : Matrix (Fin n) (Fin n) R := 1 + LinearMap.toMatrix' (B (c - e))
  have hN (c v : Fin n → R) : π ((N c).mulVec v) = π c * π v := by
    simp [N, Matrix.add_mulVec, Matrix.sub_mulVec, LinearMap.toMatrix'_mulVec, hB, he]
  have hNe : N e = ((1 : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) := by simp [N]
  have hNc : Continuous N := continuous_const.add <|
    (continuous_of_linearMap (LinearMap.toMatrix'.toLinearMap ∘ₗ B)).comp
      (continuous_id.sub continuous_const)
  -- So `c ↦ π (N c)⁻¹ e` is continuous at `e`, with value `1`.
  have hev : Continuous fun M : Matrix (Fin n) (Fin n) R ↦ π (M.mulVec e) :=
    (continuous_of_linearMap π).comp (continuous_id.matrix_mulVec continuous_const)
  have hinv : ContinuousAt (Ring.inverse ∘ N) e :=
    ContinuousAt.comp (hNe ▸ IsOpenUnits.continuousAt_ringInverse 1) hNc.continuousAt
  have hinv1 : π ((Ring.inverse (N e)).mulVec e) = 1 := by simp [hNe, he]
  refine .of_nhds_one fun U hU ↦ ?_
  rw [← he, ← (isOpenQuotientMap_of_surjective hπ).isOpenMap.map_nhds_eq
    (continuous_of_linearMap π).continuousAt, Filter.eventually_map]
  have hunit : ∀ᶠ c in 𝓝 e, IsUnit (N c) := hNc.continuousAt.eventually <|
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.mem_nhds ⟨1, hNe.symm⟩
  filter_upwards [hunit, (hev.continuousAt.comp hinv) (hinv1.symm ▸ hU)] with c hc hcU
  have hr : π c * π ((Ring.inverse (N c)).mulVec e) = 1 := by
    rw [← hN, Matrix.mulVec_mulVec, Ring.mul_inverse_cancel _ hc, Matrix.one_mulVec, he]
  -- Multiplication by `π c` is surjective, hence injective, so the right inverse is an inverse.
  have hinj : Function.Injective (LinearMap.mulLeft R (π c)) :=
    OrzechProperty.injective_of_surjective_endomorphism _ fun y ↦
      ⟨_ * y, by rw [LinearMap.mulLeft_apply, ← mul_assoc, hr, one_mul]⟩
  exact ⟨⟨π c, _, hr, hinj (by simp [← mul_assoc, hr])⟩, rfl, hcU⟩

/-- **The units of a finite-dimensional division algebra are compact modulo the powers of a
contracting scalar.** Let `K` be a locally compact Hausdorff topological field with continuous
inversion (`IsOpenUnits`), with a unit `t` such that `t ^ n → 0`, and let `D` be a
finite-dimensional division algebra over `K` with the module topology. Then the quotient of `Dˣ` by
the powers of `t` is compact. -/
theorem compactSpace_units_quotient_zpowers (K D : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [IsOpenUnits K] [Ring D] [IsDomain D]
    [Algebra K D] [FiniteDimensional K D] [TopologicalSpace D] [IsModuleTopology K D] {t : Kˣ}
    (ht : IsTopologicallyNilpotent (t : K)) :
    CompactSpace (Dˣ ⧸ Subgroup.zpowers (Units.map (algebraMap K D).toMonoidHom t)) := by
  let _ : DivisionRing D := divisionRingOfFiniteDimensional K D
  have := IsOpenUnits.t2Space K
  have := isOpenUnits K D
  have := isTopologicalRing K D
  have := TauCeti.ModuleTopology.t2Space (Module.finBasis K D)
  have := TauCeti.ModuleTopology.locallyCompactSpace (Module.finBasis K D)
  exact Units.compactSpace_quotient_zpowers
    (ht.map (φ := algebraMap K D) (continuous_algebraMap K D))

end IsModuleTopology

namespace Subalgebra

/-- The inclusion in a subalgebra `E` of the group of the units of the algebra that lie in `E`
together with their inverse. -/
def unitsHom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (E : Subalgebra R A) :
    E.toSubmonoid.units →* E :=
  ((Units.coeHom A).comp E.toSubmonoid.units.subtype).codRestrict E
    fun t ↦ E.val_mem_of_mem_units t.property

@[simp]
theorem unitsHom_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (E : Subalgebra R A) (t : E.toSubmonoid.units) :
    E.unitsHom t = ⟨(t : Aˣ), E.val_mem_of_mem_units t.property⟩ :=
  (rfl)

variable {K A : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [Ring A] [Algebra K A]
  [FiniteDimensional K A] [TopologicalSpace A] [IsModuleTopology K A] (E : Subalgebra K A)

/-- A subalgebra of a finite-dimensional algebra over a topological field with open units has open
units, for the subspace topology. -/
theorem isOpenUnits [IsOpenUnits K] : IsOpenUnits E :=
  have : IsModuleTopology K E := inferInstanceAs (IsModuleTopology K E.toSubmodule)
  IsModuleTopology.isOpenUnits K E

/-- Over a topological field with open units, the group of the units that lie in a subalgebra `E` of
a finite-dimensional algebra is openly embedded in `E`. -/
theorem isOpenEmbedding_unitsHom [IsOpenUnits K] : IsOpenEmbedding E.unitsHom := by
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing K A
  have : IsOpenUnits A := IsModuleTopology.isOpenUnits K A
  have hval := IsOpenUnits.isOpenEmbedding_unitsVal (M := A)
  have hcomp : IsEmbedding (Subtype.val ∘ E.unitsHom) := hval.isEmbedding.comp .subtypeVal
  refine ⟨.of_comp (continuous_induced_rng.2 hcomp.continuous) continuous_subtypeVal hcomp, ?_⟩
  convert hval.isOpen_range.preimage (continuous_subtypeVal (p := (· ∈ E)))
  ext e
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨u, hu⟩
    exact ⟨⟨u, E.mem_units_iff_val_mem.2 (hu ▸ e.property)⟩, Subtype.ext hu⟩

/-- The group of units of a subalgebra of a finite-dimensional algebra over a Hausdorff topological
field is closed in the group of units of the algebra. -/
theorem isClosed_units [T2Space K] : IsClosed (E.toSubmonoid.units : Set Aˣ) := by
  have h : (E.toSubmonoid.units : Set Aˣ) = Units.val ⁻¹' (E.toSubmodule : Set A) :=
    Set.ext fun _ ↦ E.mem_units_iff_val_mem
  exact h ▸ E.toSubmodule.isClosed_of_isModuleTopology.preimage Units.continuous_val

end Subalgebra
