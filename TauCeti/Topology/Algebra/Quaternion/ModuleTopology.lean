/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.Algebra.Quaternion.Map
public import TauCeti.Algebra.Quaternion.ReducedCharpoly
public import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Group.Units.CompactQuotient
import TauCeti.Topology.Algebra.Group.Units.Embedding
import TauCeti.Topology.Algebra.Module.Baire
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The module topology on quaternion algebras

For a topological commutative ring `R`, equip `Q = ℍ[R,a,b,c]` with the module topology.
Scalars embed topologically in `Q`, and coefficient change inherits continuity, openness
and the embedding property from the map of scalars.

The unit-group topology records both a quaternion and its inverse. With this topology,
the reduced norm is continuous on units, and continuous homomorphisms of coefficient rings
induce continuous maps on quaternion units. The inclusion `Qˣ → Q` is
a topological embedding exactly when `Rˣ → R` is one. Thus one can use the subspace topology
over a topological field by `Units.isEmbedding_val₀`. Over the finite adeles of a number
field, `IsDedekindDomain.FiniteAdeleRing.not_isEmbedding_val` rules this out.

Over a σ-compact Hausdorff ring the unit group `Qˣ` is σ-compact, which is the hypothesis of the
open mapping theorem for homomorphisms out of `Qˣ`.

When `Q` is a division algebra over a locally compact field with a unit whose powers tend to zero,
`Qˣ` is compact modulo the powers of this scalar
(`QuaternionAlgebra.compactSpace_units_quotient_zpowers`).

Let `Q` be a division algebra over a Hausdorff field. The regular elliptic elements, whose reduced
characteristic polynomial is irreducible and separable, form an open set
(`QuaternionAlgebra.isOpen_setOf_irreducible_and_separable_reducedCharpoly`). If `Q` is central and
the field is not discrete, they are dense in `Q` and in `Qˣ`
(`QuaternionAlgebra.dense_setOf_irreducible_and_separable_reducedCharpoly` and
`QuaternionAlgebra.dense_setOf_units_irreducible_and_separable_reducedCharpoly`).

The results apply to any topology on `Q` satisfying `IsModuleTopology R Q`. The usual topology
on the real Hamilton quaternions `ℍ[ℝ]` satisfies this condition by
`isModuleTopologyOfFiniteDimensional`.
-/

public section

open scoped Quaternion
open Topology

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (a b c : R) [TopologicalSpace ℍ[R,a,b,c]] [IsModuleTopology R ℍ[R,a,b,c]]

/-- Quaternion coordinates identify the module topology with the product topology. -/
theorem isHomeomorph_equivTuple : IsHomeomorph (equivTuple a b c) := by
  simpa only [LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology, coe_linearEquivTuple]
    using (linearEquivTuple a b c).toContinuousLinearEquivOfIsModuleTopology.isHomeomorph

/-- The scalar inclusion is a topological embedding for the module topology. -/
@[fun_prop]
theorem isEmbedding_algebraMap : IsEmbedding (algebraMap R ℍ[R,a,b,c]) := by
  exact Function.LeftInverse.isEmbedding (g := algebraMap R ℍ[R,a,b,c])
    (f := reₗ a b c) (fun r ↦ by simp [algebraMap_eq])
    (IsModuleTopology.continuous_of_linearMap _) (continuous_algebraMap ..)

/-- Over a Hausdorff base the scalar quaternions form a closed copy of the base ring. -/
@[fun_prop]
theorem isClosedEmbedding_algebraMap [T2Space R] :
    IsClosedEmbedding (algebraMap R ℍ[R,a,b,c]) := by
  have := TauCeti.ModuleTopology.t2Space (basisOneIJK a b c)
  exact Function.LeftInverse.isClosedEmbedding (g := algebraMap R ℍ[R,a,b,c])
    (f := reₗ a b c) (fun r ↦ by simp [algebraMap_eq])
    (IsModuleTopology.continuous_of_linearMap _) (continuous_algebraMap ..)

/-- The unit group of a quaternion algebra over a σ-compact Hausdorff ring is σ-compact. -/
instance sigmaCompactSpace_units [T2Space R] [SigmaCompactSpace R] :
    SigmaCompactSpace ℍ[R,a,b,c]ˣ := by
  have := TauCeti.ModuleTopology.t2Space (basisOneIJK a b c)
  have := IsModuleTopology.isTopologicalRing R ℍ[R,a,b,c]
  have := TauCeti.ModuleTopology.sigmaCompactSpace (basisOneIJK a b c)
  infer_instance

/-- Quaternion conjugation is continuous for the module topology. -/
instance : ContinuousStar ℍ[R,a,b,c] where
  continuous_star := by
    have := IsModuleTopology.toContinuousAdd R ℍ[R,a,b,c]
    exact IsModuleTopology.continuous_of_linearMap
      (R := R) (A := ℍ[R,a,b,c]) (B := ℍ[R,a,b,c])
      { toFun := star, map_add' := star_add, map_smul' := star_smul }

/-- The reduced norm is continuous on units with their unit-group topologies. -/
@[fun_prop]
theorem continuous_units_map_normFormMonoidHom :
    Continuous (Units.map (normFormMonoidHom a b c)) := by
  apply Units.continuous_map
  exact (normForm a b c).continuous.congr fun x ↦ (normFormMonoidHom_apply a b c x).symm

/-- The quaternion units carry the subspace topology if and only if the scalar units do. -/
@[simp]
theorem isEmbedding_units_val_iff :
    IsEmbedding (Units.val : ℍ[R,a,b,c]ˣ → ℍ[R,a,b,c]) ↔ IsEmbedding (Units.val : Rˣ → R) := by
  constructor
  · -- The scalar embedding induces an embedding on units for the unit-group topologies.
    intro h
    have he : IsEmbedding (algebraMap R ℍ[R,a,b,c]).toMonoidHom :=
      isEmbedding_algebraMap a b c
    apply he.of_comp_iff.mp
    simpa only [Function.comp_def, Units.coe_map] using h.comp he.units_map
  · intro h
    rw [Units.isEmbedding_val_iff_continuousOn_inverse] at h ⊢
    have hinv := h.comp (normForm a b c).continuous.continuousOn
      (s := {x | IsUnit x}) (fun x hx ↦ (isUnit_iff_normForm_isUnit a b c x).mp hx)
    exact (hinv.smul continuousOn_star).congr fun x _ ↦ ringInverse_eq_smul_star a b c x

/-- **A quaternion algebra over a ring with open units has open units**: `x` is invertible exactly
when its reduced norm is. -/
instance instIsOpenUnits [IsOpenUnits R] : IsOpenUnits ℍ[R,a,b,c] where
  isOpenEmbedding_unitsVal := by
    have h : IsOpenEmbedding (Units.val : Rˣ → R) := IsOpenUnits.isOpenEmbedding_unitsVal
    refine ⟨(isEmbedding_units_val_iff a b c).2 h.isEmbedding, ?_⟩
    have hr : Set.range (Units.val : ℍ[R,a,b,c]ˣ → ℍ[R,a,b,c]) =
        normForm a b c ⁻¹' Set.range (Units.val : Rˣ → R) :=
      Set.ext fun x ↦ isUnit_iff_normForm_isUnit a b c x
    exact hr ▸ h.isOpen_range.preimage (normForm a b c).continuous

section Field

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  (a b c : K) [TopologicalSpace ℍ[K,a,b,c]] [IsModuleTopology K ℍ[K,a,b,c]] [IsDomain ℍ[K,a,b,c]]

/-- Let `K` be a locally compact field with a unit `t` such that `t ^ n → 0`. The unit group of a
quaternion division algebra over `K` is compact modulo the powers of the scalar `t`. -/
theorem compactSpace_units_quotient_zpowers [LocallyCompactSpace K] [IsOpenUnits K] {t : Kˣ}
    (ht : IsTopologicallyNilpotent (t : K)) :
    CompactSpace (ℍ[K,a,b,c]ˣ ⧸
      Subgroup.zpowers (Units.map (algebraMap K ℍ[K,a,b,c]).toMonoidHom t)) := by
  let _ : DivisionRing ℍ[K,a,b,c] := divisionRingOfFiniteDimensional K _
  have := IsOpenUnits.t2Space K
  have := IsModuleTopology.isTopologicalRing K ℍ[K,a,b,c]
  have := TauCeti.ModuleTopology.t2Space (basisOneIJK a b c)
  have := TauCeti.ModuleTopology.locallyCompactSpace (basisOneIJK a b c)
  exact Units.compactSpace_quotient_zpowers
    (ht.map (φ := algebraMap K ℍ[K,a,b,c]) (continuous_algebraMap K _))

variable [T2Space K]

/-- In a quaternion division algebra over a Hausdorff topological field, the regular elliptic
elements, whose reduced characteristic polynomial is irreducible and separable, form an open set. -/
theorem isOpen_setOf_irreducible_and_separable_reducedCharpoly :
    IsOpen {x : ℍ[K,a,b,c] |
      Irreducible (reducedCharpoly a b c x) ∧ (reducedCharpoly a b c x).Separable} := by
  have htr : Continuous (reducedTrace a b c) := IsModuleTopology.continuous_of_linearMap _
  have h : {x : ℍ[K,a,b,c] |
      Irreducible (reducedCharpoly a b c x) ∧ (reducedCharpoly a b c x).Separable} =
      (Set.range (algebraMap K ℍ[K,a,b,c]))ᶜ ∩ {x | (2 : K) ≠ 0 ∨ reducedTrace a b c x ≠ 0} := by
    ext x
    exact (and_congr_right separable_reducedCharpoly_iff).trans
      (and_congr_left' irreducible_reducedCharpoly_iff)
  rw [h]
  exact (isClosedEmbedding_algebraMap a b c).isClosed_range.isOpen_compl.inter
    (isOpen_const.union (isOpen_ne_fun htr continuous_const))

variable [(𝓝[≠] (0 : K)).NeBot] [Algebra.IsCentral K ℍ[K,a,b,c]]

/-- **Regular elliptic elements are dense in a quaternion division algebra.** In a central
quaternion division algebra over a nondiscrete Hausdorff topological field, the elements whose
reduced characteristic polynomial is irreducible and separable are dense: they contain the
complement of two proper subspaces, the scalars and the elements of reduced trace zero. -/
theorem dense_setOf_irreducible_and_separable_reducedCharpoly :
    Dense {x : ℍ[K,a,b,c] |
      Irreducible (reducedCharpoly a b c x) ∧ (reducedCharpoly a b c x).Separable} := by
  have := IsModuleTopology.isTopologicalRing K ℍ[K,a,b,c]
  have : (𝓝[{x : K | IsUnit x}] 0).NeBot := by
    simpa only [isUnit_iff_ne_zero, ← Set.compl_singleton_eq] using ‹(𝓝[≠] (0 : K)).NeBot›
  let p : Fin 2 → Submodule K ℍ[K,a,b,c] :=
    ![LinearMap.range (Algebra.linearMap K _), LinearMap.ker (reducedTrace a b c)]
  refine (Submodule.dense_iInter_compl (p := p) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨fun h ↦ ?_, fun h ↦ ?_⟩)).mono fun x hx ↦ ?_
  · exact (isClosedEmbedding_algebraMap a b c).isClosed_range
  · exact isClosed_singleton.preimage
      (IsModuleTopology.continuous_of_linearMap (reducedTrace a b c))
  · obtain ⟨r, hr⟩ := h.ge (Submodule.mem_top (x := (⟨0, 1, 0, 0⟩ : ℍ[K,a,b,c])))
    simpa [algebraMap_eq] using congrArg imI hr
  · exact reducedTrace_ne_zero a b c (LinearMap.ker_eq_top.1 h)
  · obtain ⟨h0, h1⟩ : x ∉ p 0 ∧ x ∉ p 1 := Fin.forall_fin_two.1 (Set.mem_iInter.1 hx)
    have hirr := irreducible_reducedCharpoly_iff.2 (by simpa [p] using h0)
    exact ⟨hirr, (separable_reducedCharpoly_iff hirr).2 (.inr h1)⟩

omit [T2Space K] in
/-- In the unit group of a central quaternion division algebra over a nondiscrete topological field
with continuous inversion, the regular elliptic elements are dense. -/
theorem dense_setOf_units_irreducible_and_separable_reducedCharpoly [IsOpenUnits K] :
    Dense {u : ℍ[K,a,b,c]ˣ |
      Irreducible (reducedCharpoly a b c u) ∧ (reducedCharpoly a b c u).Separable} :=
  have := IsOpenUnits.t2Space K
  (dense_setOf_irreducible_and_separable_reducedCharpoly a b c).preimage
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap

end Field

end QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

open _root_.QuaternionAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]
  [TopologicalSpace R] [TopologicalSpace S]
  (a b c : R) {a' b' c' : S} [TopologicalSpace ℍ[R,a,b,c]] [IsModuleTopology R ℍ[R,a,b,c]]
  [TopologicalSpace ℍ[S,a',b',c']]
  (f : R →+* S) (ha : f a = a') (hb : f b = b') (hc : f c = c')

section
variable [ContinuousAdd ℍ[S,a',b',c']] [ContinuousSMul S ℍ[S,a',b',c']]

/-- Continuous coefficient maps give continuous ring maps on quaternion algebras. -/
@[fun_prop]
theorem continuous_map (hf : Continuous f) : Continuous (map a b c f ha hb hc) :=
  IsModuleTopology.continuous_of_linearMapₛₗ hf
    { (map a b c f ha hb hc).toAddMonoidHom with map_smul' := map_smulₛₗ a b c f ha hb hc }

/-- A continuous coefficient change also acts continuously on quaternion units. -/
@[fun_prop]
theorem continuous_units_map (hf : Continuous f) :
    Continuous (Units.map (map a b c f ha hb hc).toMonoidHom) :=
  Units.continuous_map (continuous_map a b c f ha hb hc hf)

end

variable [IsTopologicalRing R] [IsTopologicalRing S] [IsModuleTopology S ℍ[S,a',b',c']]

/-- A topological embedding of coefficient rings induces one of quaternion algebras. -/
@[fun_prop]
theorem isEmbedding_map (hf : IsEmbedding f) : IsEmbedding (map a b c f ha hb hc) := by
  rw [map_eq_comp_piMap]
  exact ((Equiv.isHomeomorph_symm_iff _).mpr (isHomeomorph_equivTuple a' b' c')).isEmbedding.comp
    ((IsEmbedding.piMap fun _ ↦ hf).comp (isHomeomorph_equivTuple a b c).isEmbedding)

/-- An open homomorphism of coefficient rings induces an open map of quaternion algebras. -/
theorem isOpenMap_map (hf : IsOpenMap f) : IsOpenMap (map a b c f ha hb hc) := by
  rw [map_eq_comp_piMap]
  exact ((Equiv.isHomeomorph_symm_iff _).mpr (isHomeomorph_equivTuple a' b' c')).isOpenMap.comp
    ((IsOpenMap.piMap (fun _ ↦ hf) (by simp)).comp (isHomeomorph_equivTuple a b c).isOpenMap)

/-- A homeomorphism of coefficient rings induces one of quaternion algebras. -/
theorem isHomeomorph_map (hf : IsHomeomorph f) : IsHomeomorph (map a b c f ha hb hc) :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨isEmbedding_map a b c f ha hb hc hf.isEmbedding,
      (map_surjective_iff a b c f ha hb hc).mpr hf.surjective⟩

end TauCeti.QuaternionAlgebra
