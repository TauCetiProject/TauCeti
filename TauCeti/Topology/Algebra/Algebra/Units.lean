/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
public import TauCeti.Algebra.Algebra.Subalgebra.Units
public import TauCeti.RingTheory.Norm.Units
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Separation.Connected
import TauCeti.Algebra.Algebra.Units.BaseChange
import TauCeti.Algebra.Algebra.Units.Hom
import TauCeti.Topology.Algebra.Algebra.Norm.Basic
import TauCeti.Topology.Algebra.Field
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Strict
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Group.Units.CompactQuotient
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.IsOpenUnits
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Units of finite algebras with the module topology

Let `D` be a finite algebra, not necessarily commutative, over a commutative topological ring `R`,
with its `R`-module topology. If `R` has open units, then so does `D`: in a presentation `Rⁿ → D` of
the module, multiplication by an element close to `1` lifts to a matrix close to `1`, which is
invertible. If `D` is free as a module and `R` is locally compact and totally disconnected, then
`Dˣ` is a nonarchimedean group.

If `D` is a finite-dimensional division algebra over a locally compact Hausdorff topological field
`K` with continuous inversion, and `t` is a unit of `K` with `t ^ n → 0`, then `Dˣ` is compact
modulo the powers of the scalar `t`, hence modulo its centre. The norm takes `t` to a
positive power of `t`, so it follows that the norm `Dˣ → Kˣ` is a proper map.

If `D` is a free algebra over a local ring `K`, for instance any algebra over a field, and `A` is
its base change to a commutative topological `K`-algebra `R` that contains `K` as a closed subring,
for instance to the adeles of a number field, then the group `Dˣ Rˣ` of the products of a unit of
`D` and a scalar unit is closed in `Aˣ`.

If a subalgebra `E` of any topological algebra has open units, then the group of the units of the
algebra that lie in `E` with their inverse is openly embedded in `E`. This applies to every
subalgebra of a finite-dimensional algebra over a topological field with open units. If the field is
Hausdorff, this group is closed in the group of units of the algebra.

## Main results

* `IsModuleTopology.isOpenUnits`: a finite algebra over a commutative ring with open units has open
  units.
* `IsModuleTopology.nonarchimedeanGroup_units`: the units of a finite free algebra over a locally
  compact and totally disconnected commutative ring form a nonarchimedean group.
* `IsModuleTopology.compactSpace_units_quotient_zpowers`: `Dˣ ⧸ t ^ ℤ` is compact for a
  finite-dimensional division algebra `D` over such a field and a unit `t` with `t ^ n → 0`.
* `IsModuleTopology.compactSpace_units_quotient_center`: for such `K` and `D` the group `Dˣ` is
  compact modulo its centre.
* `IsModuleTopology.isProperMap_normUnits`: for such `K` and `D` the norm `Dˣ → Kˣ` is proper.
* `IsModuleTopology.continuous_subgroup_units_of_forall_eq`: a homomorphism between subgroups of
  the units of two algebras, the first one with the module topology, is continuous if it is the
  restriction of a linear map between the algebras.
* `IsModuleTopology.continuous_subgroup_units_of_linearMap`: a homomorphism between subgroups of
  the units of two algebras over a topological field, the first one with the module topology, is
  continuous if it is the restriction of a linear map defined on a subspace.
* `IsModuleTopology.continuous_centralizerUnitsCongr_of_forall_eq`,
  `IsModuleTopology.continuous_centralizerUnitsCongr`: the same for the isomorphism between the
  centralizers of two units given by an isomorphism between their centralizers in the algebras.
* `IsBaseChange.isClosed_range_unitsMap_sup_range_algebraMap`: `Dˣ Rˣ` is closed in `Aˣ`.
* `Subalgebra.isOpenEmbedding_unitsHom`: the group of units of a subalgebra with open units is
  openly embedded in it.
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

/-- **The units of a finite free algebra over a locally compact and totally disconnected commutative
ring form a nonarchimedean group**, for the module topology on the algebra, which need not be
commutative. This applies to finite-dimensional algebras over a nonarchimedean local field. -/
theorem nonarchimedeanGroup_units (R D : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [LocallyCompactSpace R] [TotallyDisconnectedSpace R] [Ring D]
    [Algebra R D] [Module.Free R D] [Module.Finite R D] [TopologicalSpace D]
    [IsModuleTopology R D] : NonarchimedeanGroup Dˣ := by
  have := isTopologicalRing R D
  let b := Module.Free.chooseBasis R D
  have := TauCeti.ModuleTopology.locallyCompactSpace b
  have : TotallyDisconnectedSpace D :=
    (TauCeti.ModuleTopology.equivFunHomeomorph b).symm.totallyDisconnectedSpace
  exact TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace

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

/-- **The units of a finite-dimensional division algebra are compact modulo their centre.** The
base field `K` is a locally compact topological field with continuous inversion that contains a unit
`t` with `t ^ n → 0`. -/
theorem compactSpace_units_quotient_center (K D : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [IsOpenUnits K] [Ring D] [IsDomain D]
    [Algebra K D] [FiniteDimensional K D] [TopologicalSpace D] [IsModuleTopology K D] {t : Kˣ}
    (ht : IsTopologicallyNilpotent (t : K)) : CompactSpace (Dˣ ⧸ Subgroup.center Dˣ) := by
  have := compactSpace_units_quotient_zpowers K D ht
  exact Subgroup.compactSpace_quotient_of_le <| Subgroup.zpowers_le.2 <|
    Subgroup.range_unitsMap_algebraMap_le_center K D ⟨t, rfl⟩

/-- **The norm of a finite-dimensional division algebra over a locally compact field is proper** on
the groups of units. The field is required to contain a unit `t` with `t ^ n → 0`; then the scalar
`t` generates a cocompact subgroup of `Dˣ`, on which the norm is `t ^ n ↦ t ^ (d * n)`, where `d` is
the dimension of `D`. -/
theorem isProperMap_normUnits (K D : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [IsOpenUnits K] [Ring D] [IsDomain D]
    [Algebra K D] [FiniteDimensional K D] [TopologicalSpace D] [IsModuleTopology K D] {t : Kˣ}
    (ht : IsTopologicallyNilpotent (t : K)) :
    IsProperMap (TauCeti.Algebra.normUnits K : Dˣ → Kˣ) := by
  have := IsOpenUnits.t2Space K
  have := isTopologicalRing K D
  let z : Dˣ := Units.map (algebraMap K D).toMonoidHom t
  have : CompactSpace (Dˣ ⧸ (zpowersHom Dˣ z).range) := by
    rw [Subgroup.range_zpowersHom]
    exact compactSpace_units_quotient_zpowers K D ht
  have hc : Continuous (TauCeti.Algebra.normUnits K : Dˣ → Kˣ) := by
    rw [← TauCeti.Algebra.unitsMap_norm_eq_normUnits]
    exact Units.continuous_map (TauCeti.continuous_algebraNorm K D)
  refine MonoidHom.isProperMap_of_comp_of_compactSpace_quotient (j := zpowersHom _ z)
    continuous_of_discreteTopology hc ?_
  have htd : IsTopologicallyNilpotent ((t ^ Module.finrank K D : Kˣ) : K) := by
    simpa using ht.pow (n := Module.finrank K D) Module.finrank_pos.ne'
  convert ((Units.isClosedEmbedding_zpow htd).comp
    Homeomorph.ofAdd.symm.isClosedEmbedding).isProperMap using 1
  have hz : TauCeti.Algebra.normUnits K z = t ^ Module.finrank K D :=
    Units.ext (by simp [z])
  ext n
  simp [hz]

/-- **A homomorphism between groups of units which extends to a linear map of the algebras is
continuous.** Let `A` and `B` be algebras over a semiring `R` with a topology, where `A` has the
module topology and the addition and the scalar multiplication of `B` are continuous. A homomorphism
from a subgroup of `Aˣ` to a subgroup of `Bˣ` is continuous if it is the restriction of a linear map
`A → B`. -/
theorem continuous_subgroup_units_of_forall_eq {R A B : Type*} [CommSemiring R] [TopologicalSpace R]
    [Semiring A] [Algebra R A] [TopologicalSpace A] [IsModuleTopology R A]
    [Semiring B] [Algebra R B] [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul R B]
    (L : A →ₗ[R] B) {H : Subgroup Aˣ} {H' : Subgroup Bˣ} {φ : H →* H'}
    (h : ∀ w : H, ((φ w : Bˣ) : B) = L (w : Aˣ)) : Continuous φ := by
  have hLc := continuous_of_linearMap L
  exact IsEmbedding.subtypeVal.continuous_iff.2 <| Units.continuous_iff.2
    ⟨(hLc.comp (Units.continuous_val.comp continuous_subtypeVal)).congr fun w ↦ (h w).symm,
      (hLc.comp (Units.continuous_coe_inv.comp continuous_subtypeVal)).congr fun w ↦ by
        simpa using (h w⁻¹).symm⟩

/-- **A homomorphism between groups of units which is linear in the algebras is continuous.** Let
`A` and `B` be algebras over a topological field, where `A` has the module topology and the addition
and the scalar multiplication of `B` are continuous. A homomorphism from a subgroup of `Aˣ` to a
subgroup of `Bˣ` is continuous if it is the restriction of a linear map to `B`, defined on some
subspace of `A`. -/
theorem continuous_subgroup_units_of_linearMap {K A B : Type*} [Field K] [TopologicalSpace K]
    [Ring A] [Algebra K A] [TopologicalSpace A] [IsModuleTopology K A]
    [Ring B] [Algebra K B] [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul K B]
    {S : Submodule K A} (f : S →ₗ[K] B) {H : Subgroup Aˣ} {H' : Subgroup Bˣ} {φ : H →* H'}
    (hS : ∀ w ∈ H, (w : A) ∈ S)
    (h : ∀ w : H, ((φ w : Bˣ) : B) = f ⟨(w : Aˣ), hS w w.property⟩) : Continuous φ := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend f
  exact continuous_subgroup_units_of_forall_eq L fun w ↦
    (h w).trans (LinearMap.congr_fun hL ⟨(w : Aˣ), hS w w.property⟩).symm

/-- Let `A` and `B` be algebras over a semiring `R` with a topology, where `A` has the module
topology and the addition and the scalar multiplication of `B` are continuous. If an isomorphism
between the centralizers in `A` and `B` of units `u` and `v` is the restriction of a linear map `A →
B`, then the isomorphism between the centralizers of `u` and `v` in the groups of units is
continuous. -/
theorem continuous_centralizerUnitsCongr_of_forall_eq {R A B : Type*} [CommSemiring R]
    [TopologicalSpace R] [Semiring A] [Algebra R A] [TopologicalSpace A] [IsModuleTopology R A]
    [Semiring B] [Algebra R B] [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul R B]
    {u : Aˣ} {v : Bˣ}
    (e : Subalgebra.centralizer R {(u : A)} ≃ₐ[R] Subalgebra.centralizer R {(v : B)})
    (L : A →ₗ[R] B) (hL : ∀ c, (e c : B) = L c) :
    Continuous e.centralizerUnitsCongr :=
  continuous_subgroup_units_of_forall_eq L (φ := e.centralizerUnitsCongr.toMonoidHom)
    fun w ↦ (e.coe_centralizerUnitsCongr w
      (Subalgebra.coe_mem_centralizer_singleton_iff.2 w.property)).trans (hL _)

/-- Let `A` and `B` be algebras over a topological field, where `A` has the module topology and the
addition and the scalar multiplication of `B` are continuous. Then an isomorphism between the
centralizers in `A` and `B` of units `u` and `v` gives a continuous isomorphism between the
centralizers of `u` and `v` in the groups of units. -/
theorem continuous_centralizerUnitsCongr {K A B : Type*} [Field K] [TopologicalSpace K]
    [Ring A] [Algebra K A] [TopologicalSpace A] [IsModuleTopology K A]
    [Ring B] [Algebra K B] [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul K B]
    {u : Aˣ} {v : Bˣ}
    (e : Subalgebra.centralizer K {(u : A)} ≃ₐ[K] Subalgebra.centralizer K {(v : B)}) :
    Continuous e.centralizerUnitsCongr :=
  continuous_subgroup_units_of_linearMap (S := (Subalgebra.centralizer K {(u : A)}).toSubmodule)
    (φ := e.centralizerUnitsCongr.toMonoidHom)
    ((Subalgebra.val _).toLinearMap ∘ₗ e.toLinearMap)
    (fun _ hw ↦ Subalgebra.coe_mem_centralizer_singleton_iff.2 hw)
    fun w ↦ e.coe_centralizerUnitsCongr w _

end IsModuleTopology

/-- **`Dˣ Rˣ` is closed in the units of a base change.** Let `D` be a free algebra over a local ring
`K`, for instance any algebra over a field, let `R` be a commutative topological `K`-algebra that
contains `K` as a closed subring, and let `A` be the base change of `D` to `R`, with the module
topology. Then the products of a unit of `D` and a scalar unit over `R` form a closed subgroup of
`Aˣ`. -/
theorem IsBaseChange.isClosed_range_unitsMap_sup_range_algebraMap {K R D A : Type*}
    [CommRing K] [IsLocalRing K] [CommRing R] [Algebra K R] [FaithfulSMul K R] [TopologicalSpace R]
    [IsTopologicalRing R] [Ring D] [Algebra K D] [Module.Free K D] [Ring A] [Algebra R A]
    [Algebra K A] [IsScalarTower K R A] [TopologicalSpace A] [IsModuleTopology R A] {f : D →ₐ[K] A}
    (hf : IsBaseChange R f.toLinearMap) (hK : IsClosed (Set.range (algebraMap K R))) :
    IsClosed (((Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range :
      Subgroup Aˣ) : Set Aˣ) := by
  let b := Module.Free.chooseBasis K D
  have h (i) : Continuous fun x : A ↦ (hf.basis b).repr x i :=
    IsModuleTopology.continuous_of_linearMap ((hf.basis b).coord i)
  have heq : (((Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range :
      Subgroup Aˣ) : Set Aˣ) = ⋂ i, ⋂ j, (fun g : Aˣ ↦
        (hf.basis b).repr g i * (hf.basis b).repr ↑g⁻¹ j) ⁻¹' Set.range (algebraMap K R) := by
    ext g
    simpa using hf.mem_range_unitsMap_sup_range_algebraMap_iff b
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ hK.preimage
    (((h i).comp Units.continuous_val).mul ((h j).comp Units.continuous_coe_inv))

namespace Subalgebra

/-- The group of the units of an algebra that lie in a subalgebra `E` together with their inverse is
openly embedded in `E` if `E` has open units. -/
theorem isOpenEmbedding_unitsHom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [TopologicalSpace A] (E : Subalgebra R A) [IsOpenUnits E] : IsOpenEmbedding E.unitsHom := by
  have h : ⇑E.unitsHom = Units.val ∘ E.toSubmonoid.unitsEquivUnitsType :=
    funext fun t ↦ (E.val_unitsEquivUnitsType_eq_unitsHom t).symm
  -- `E` and `E.toSubmonoid` are the same topological monoid by definition.
  exact h ▸ (IsOpenUnits.isOpenEmbedding_unitsVal (M := E)).comp
    E.toSubmonoid.isHomeomorph_unitsEquivUnitsType.isOpenEmbedding

/-- The group of units of a subalgebra of an algebra over a Hausdorff topological field is closed in
the group of units of the algebra, for the module topology. -/
theorem isClosed_units {K A : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [T2Space K] [Ring A] [Algebra K A] [TopologicalSpace A] [IsModuleTopology K A]
    (E : Subalgebra K A) : IsClosed (E.toSubmonoid.units : Set Aˣ) :=
  Submonoid.isClosed_units (S := E.toSubmonoid) <| by
    rw [E.coe_toSubmonoid, E.coe_toSubsemiring, ← E.coe_toSubmodule]
    exact E.toSubmodule.isClosed_of_isModuleTopology

end Subalgebra
