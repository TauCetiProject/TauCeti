/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Algebra.Quaternion.ExtendByOne
public import TauCeti.Algebra.Quaternion.ReducedCharpoly
public import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Algebra.Quaternion.MulMatrix
import TauCeti.Topology.Algebra.Algebra.Units
import TauCeti.Topology.Algebra.Field
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Group.Units.Embedding
import TauCeti.Topology.Algebra.Module.Baire
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The module topology on quaternion algebras

For a topological commutative ring `R`, equip `Q = ℍ[R,a,b,c]` with the module topology.
Then `Q` is a topological ring, and it is Hausdorff, locally compact or second countable when `R`
is.
Scalars embed topologically in `Q`, and coefficient change inherits continuity, openness
and the embedding property from the map of scalars.

The unit-group topology records both a quaternion and its inverse. With this topology,
the reduced norm is continuous on units, and continuous homomorphisms of coefficient rings
induce continuous maps on quaternion units. The inclusion `Qˣ → Q` is
a topological embedding exactly when `Rˣ → R` is one. Thus one can use the subspace topology
over a topological field by `Units.isEmbedding_val₀`. Over the finite adeles of a number
field, `IsDedekindDomain.FiniteAdeleRing.not_isEmbedding_val` rules this out.
On the units of reduced norm `1` the two topologies agree over every ring, as the inverse of such a
unit is its conjugate. If a subfield is dense in a topological field, then the units of a quaternion
algebra over the subfield are dense in those over the field.

Over a σ-compact Hausdorff ring the unit group `Qˣ` is σ-compact, which is the hypothesis of the
open mapping theorem for homomorphisms out of `Qˣ`.

Let `Q` be a division algebra over a Hausdorff topological field. The regular elliptic elements,
whose reduced characteristic polynomial is irreducible and separable, form an open set
(`QuaternionAlgebra.isOpen_setOf_irreducible_and_separable_reducedCharpoly`). If `Q` is central and
the field is not discrete, they are dense in `Q`
(`QuaternionAlgebra.dense_setOf_irreducible_and_separable_reducedCharpoly`). If moreover inversion
is continuous on the nonzero elements of the field, they are dense in `Qˣ`
(`QuaternionAlgebra.dense_setOf_units_irreducible_and_separable_reducedCharpoly`).

If `Q` is a division algebra over a locally compact field `K` which has a nonzero topologically
nilpotent element, then `Qˣ` is compact modulo `Kˣ`, and the reduced norm `Qˣ → Kˣ` is a proper map
(`QuaternionAlgebra.isProperMap_units_map_normFormMonoidHom`). So is the pair of the reduced trace
and the reduced norm (`QuaternionAlgebra.isProperMap_prodMk_reducedTrace_normFormMonoidHom`), which
are the coefficients of the reduced characteristic polynomial.

The results apply to any topology on `Q` satisfying `IsModuleTopology R Q`. The usual topology
on the real Hamilton quaternions `ℍ[ℝ]` satisfies this condition by
`isModuleTopologyOfFiniteDimensional`. In particular `ℍ[ℝ]ˣ` is compact modulo its centre
(`Quaternion.instCompactSpaceUnitsQuotientCenter`).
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

/-- A quaternion algebra with the module topology is a topological ring. -/
instance isTopologicalRing : IsTopologicalRing ℍ[R,a,b,c] :=
  IsModuleTopology.isTopologicalRing R ℍ[R,a,b,c]

/-- A quaternion algebra over a Hausdorff ring is Hausdorff. -/
instance t2Space [T2Space R] : T2Space ℍ[R,a,b,c] :=
  TauCeti.ModuleTopology.t2Space (basisOneIJK a b c)

/-- A quaternion algebra over a locally compact ring is locally compact. -/
instance locallyCompactSpace [LocallyCompactSpace R] : LocallyCompactSpace ℍ[R,a,b,c] :=
  TauCeti.ModuleTopology.locallyCompactSpace (basisOneIJK a b c)

/-- A quaternion algebra over a second countable ring is second countable. -/
instance secondCountableTopology [SecondCountableTopology R] :
    SecondCountableTopology ℍ[R,a,b,c] :=
  TauCeti.ModuleTopology.secondCountableTopology (basisOneIJK a b c)

/-- The scalar inclusion is a topological embedding for the module topology. -/
@[fun_prop]
theorem isEmbedding_algebraMap : IsEmbedding (algebraMap R ℍ[R,a,b,c]) := by
  exact Function.LeftInverse.isEmbedding (g := algebraMap R ℍ[R,a,b,c])
    (f := reₗ a b c) (fun r ↦ by simp [algebraMap_eq])
    (IsModuleTopology.continuous_of_linearMap _) (continuous_algebraMap ..)

/-- Over a Hausdorff base the scalar quaternions form a closed copy of the base ring. -/
@[fun_prop]
theorem isClosedEmbedding_algebraMap [T2Space R] :
    IsClosedEmbedding (algebraMap R ℍ[R,a,b,c]) :=
  Function.LeftInverse.isClosedEmbedding (g := algebraMap R ℍ[R,a,b,c])
    (f := reₗ a b c) (fun r ↦ by simp [algebraMap_eq])
    (IsModuleTopology.continuous_of_linearMap _) (continuous_algebraMap ..)

/-- The unit group of a quaternion algebra over a σ-compact Hausdorff ring is σ-compact. -/
instance sigmaCompactSpace_units [T2Space R] [SigmaCompactSpace R] :
    SigmaCompactSpace ℍ[R,a,b,c]ˣ := by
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

omit [IsTopologicalRing R] in
/-- On the units of reduced norm `1` the unit-group topology is the subspace topology of the
quaternion algebra, over every topological ring: the inverse of such a unit is its conjugate. This
fails for the whole unit group, see `isEmbedding_units_val_iff`. -/
theorem isEmbedding_units_val_ker_normFormMonoidHom :
    IsEmbedding fun x : (Units.map (normFormMonoidHom a b c)).ker ↦
      ((x : ℍ[R,a,b,c]ˣ) : ℍ[R,a,b,c]) := by
  refine ⟨?_, Units.val_injective.comp Subtype.val_injective⟩
  -- on units of norm `1` the inverse is the conjugate
  let f : ℍ[R,a,b,c] → ℍ[R,a,b,c] × ℍ[R,a,b,c]ᵐᵒᵖ := fun x ↦ (x, .op (star x))
  have hf : Continuous f := by fun_prop
  refine .of_comp (Units.continuous_val.comp continuous_subtypeVal) hf ?_
  convert Units.isInducing_embedProduct.comp IsInducing.subtypeVal using 1
  ext1 x
  have hx := (TauCeti.QuaternionAlgebra.mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 x.property
  refine Prod.ext rfl (congrArg MulOpposite.op (Units.inv_eq_of_mul_eq_one_right ?_).symm)
  rw [self_mul_star, hx, coe_one]

/-- A map to a quaternion algebra is continuous at a point if its four coordinates are. -/
@[fun_prop]
theorem continuousAt_mk {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ f₃ : X → R} {x : X}
    (h₀ : ContinuousAt f₀ x) (h₁ : ContinuousAt f₁ x) (h₂ : ContinuousAt f₂ x)
    (h₃ : ContinuousAt f₃ x) :
    ContinuousAt (fun x ↦ (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : ℍ[R,a,b,c])) x := by
  rw [(isHomeomorph_equivTuple a b c).isInducing.continuousAt_iff]
  refine continuousAt_pi.2 fun i ↦ ?_
  fin_cases i <;> simpa [Function.comp_def]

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

/-- A quaternion algebra over a ring with open units has open units. -/
instance instIsOpenUnits [IsOpenUnits R] : IsOpenUnits ℍ[R,a,b,c] :=
  IsModuleTopology.isOpenUnits R _

section Field

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  (a b c : K) [TopologicalSpace ℍ[K,a,b,c]] [IsModuleTopology K ℍ[K,a,b,c]] [IsDomain ℍ[K,a,b,c]]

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
    rw [Set.mem_ofPred_eq, and_congr_right separable_reducedCharpoly_iff,
      irreducible_reducedCharpoly_iff]
    simp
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
  have hp : ∀ i, p i ≠ ⊤ := by
    refine Fin.forall_fin_two.2 ⟨fun h ↦ ?_, ?_⟩
    · have hi : (⟨0, 1, 0, 0⟩ : ℍ[K,a,b,c]) ∈ p 0 := h ▸ Submodule.mem_top
      obtain ⟨r, hr⟩ : ∃ r, algebraMap K ℍ[K,a,b,c] r = ⟨0, 1, 0, 0⟩ := by simpa [p] using hi
      simpa [algebraMap_eq] using congrArg imI hr
    · simpa [p, LinearMap.ker_eq_top] using reducedTrace_ne_zero a b c
  have hpc : ∀ i, IsClosed (p i : Set ℍ[K,a,b,c]) := fun i ↦ (p i).isClosed_of_isModuleTopology
  refine (Submodule.dense_iInter_compl hpc hp).mono fun x hx ↦ ?_
  obtain ⟨h0, h1⟩ : x ∉ (algebraMap K ℍ[K,a,b,c]).range ∧ reducedTrace a b c x ≠ 0 := by
    simpa [p, Fin.forall_fin_two] using hx
  have hirr := irreducible_reducedCharpoly_iff.2 h0
  exact ⟨hirr, (separable_reducedCharpoly_iff hirr).2 (.inr h1)⟩

omit [T2Space K] in
/-- In the unit group of a central quaternion division algebra over a nondiscrete Hausdorff
topological field with continuous inversion, the regular elliptic elements are dense. -/
theorem dense_setOf_units_irreducible_and_separable_reducedCharpoly [IsOpenUnits K] :
    Dense {u : ℍ[K,a,b,c]ˣ |
      Irreducible (reducedCharpoly a b c u) ∧ (reducedCharpoly a b c u).Separable} :=
  have := IsOpenUnits.t2Space K
  (dense_setOf_irreducible_and_separable_reducedCharpoly a b c).preimage
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap

end Field

section LocallyCompactField

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K]
  [IsOpenUnits K] (a b c : K) [TopologicalSpace ℍ[K,a,b,c]] [IsModuleTopology K ℍ[K,a,b,c]]
  [IsDomain ℍ[K,a,b,c]] {t : Kˣ}

/-- **The reduced norm of a quaternion division algebra over a locally compact field is proper** on
the groups of units. The field is required to contain a unit `t` with `t ^ n → 0`. The square of the
reduced norm is the norm of the algebra, so this is a case of
`IsModuleTopology.isProperMap_normUnits`. -/
theorem isProperMap_units_map_normFormMonoidHom (ht : IsTopologicallyNilpotent (t : K)) :
    IsProperMap (Units.map (normFormMonoidHom a b c)) := by
  have := IsOpenUnits.t2Space K
  refine isProperMap_of_comp_of_t2 (continuous_units_map_normFormMonoidHom a b c)
    (continuous_pow 2) ?_
  convert IsModuleTopology.isProperMap_normUnits K ℍ[K,a,b,c] ht using 1
  ext u
  simp [Algebra.norm_quaternionAlgebra_apply]

/-- On the units of a quaternion division algebra over a locally compact field `K` which contains a
unit `t` with `t ^ n → 0`, the pair of the reduced trace and the reduced norm is a proper map to
`K × Kˣ`. -/
theorem isProperMap_prodMk_reducedTrace_normFormMonoidHom (ht : IsTopologicallyNilpotent (t : K)) :
    IsProperMap fun u : ℍ[K,a,b,c]ˣ ↦
      (reducedTrace a b c u, Units.map (normFormMonoidHom a b c) u) := by
  have := IsOpenUnits.t2Space K
  have : Continuous (reducedTrace a b c) := IsModuleTopology.continuous_of_linearMap _
  have := continuous_units_map_normFormMonoidHom a b c
  exact isProperMap_of_comp_of_t2 (by fun_prop) continuous_snd
    (isProperMap_units_map_normFormMonoidHom a b c ht)

end LocallyCompactField

end QuaternionAlgebra

/-- **The group `ℍˣ` is compact modulo its centre**, for the usual topology on the real Hamilton
quaternions. -/
instance Quaternion.instCompactSpaceUnitsQuotientCenter :
    CompactSpace (ℍ[ℝ]ˣ ⧸ Subgroup.center ℍ[ℝ]ˣ) := by
  have : IsModuleTopology ℝ ℍ[ℝ] := isModuleTopologyOfFiniteDimensional
  let t : ℝˣ := Units.mk0 2⁻¹ (by norm_num)
  exact IsModuleTopology.compactSpace_units_quotient_center ℝ ℍ[ℝ] (t := t)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp [t]) (by norm_num [t]))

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

omit [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace ℍ[R,a,b,c]]
  [IsModuleTopology R ℍ[R,a,b,c]] in
/-- A coefficient map with dense range induces a map of quaternion algebras with dense range. -/
theorem denseRange_map (hf : DenseRange f) : DenseRange (map a b c f ha hb hc) := by
  rw [map_eq_comp_piMap]
  refine (Equiv.surjective _).denseRange.comp ?_
    ((Equiv.isHomeomorph_symm_iff _).2 (isHomeomorph_equivTuple a' b' c')).continuous
  rw [DenseRange, (Equiv.surjective _).range_comp]
  exact DenseRange.piMap fun _ ↦ hf

/-- If a subfield `K` is dense in a topological field `L`, then the units of a quaternion algebra
over `K` are dense in the units of its base change to `L`. -/
theorem denseRange_units_map {K L : Type*} [Field K] [Field L] [TopologicalSpace L]
    [IsTopologicalDivisionRing L] (a b c : K) {a' b' c' : L} (f : K →+* L)
    (ha : f a = a') (hb : f b = b') (hc : f c = c') [TopologicalSpace ℍ[L,a',b',c']]
    [IsModuleTopology L ℍ[L,a',b',c']] (hf : DenseRange f) :
    DenseRange (Units.map (map a b c f ha hb hc).toMonoidHom) := by
  by_cases hT : T1Space L
  · refine ((denseRange_map a b c f ha hb hc hf).preimage
      IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap).mono ?_
    rintro g ⟨x, hx⟩
    have hx' : IsUnit x := by
      rw [isUnit_iff_normForm_isUnit, ← isUnit_map_iff f, ← normForm_map a b c f ha hb hc, hx,
        ← isUnit_iff_normForm_isUnit]
      exact g.isUnit
    exact ⟨hx'.unit, Units.ext (by simpa using hx)⟩
  · -- if `L` is not Hausdorff, then its topology is indiscrete
    have := DivisionRing.indiscreteTopology_of_not_t1Space hT
    refine fun g ↦ closure_mono (Set.singleton_subset_iff.2 (Set.mem_range_self 1))
      (specializes_iff_mem_closure.1 (Inseparable.specializes ?_))
    have hi := ((isEmbedding_units_val_iff a' b' c').2 Units.isEmbedding_val₀).isInducing
    rw [← hi.inseparable_iff, ← (isHomeomorph_equivTuple a' b' c').isInducing.inseparable_iff,
      inseparable_pi]
    exact fun _ ↦ .all _ _

/-- The extension by one of quaternions along a continuous section is continuous. -/
theorem continuous_extendByOne {p : R →+* S} {s : S →+ R} (hs : ∀ t y, s (p t * y) = t * s y)
    (hps : ∀ y, p (s y) = y) (ha : p a = a') (hb : p b = b') (hc : p c = c') (hsc : Continuous s) :
    Continuous (extendByOne a b c p s hs hps ha hb hc) := by
  have hx (i : Fin 4) : Continuous fun x : ℍ[S,a',b',c'] ↦ s (equivTuple a' b' c' x i) :=
    hsc.comp ((continuous_apply i).comp (isHomeomorph_equivTuple a' b' c').continuous)
  rw [(isHomeomorph_equivTuple a b c).isInducing.continuous_iff]
  refine continuous_pi fun i ↦ ?_
  simp only [Function.comp_def, extendByOne_apply]
  fin_cases i
  · simpa using (hx 0).add_const (1 - s 1)
  · simpa using hx 1
  · simpa using hx 2
  · simpa using hx 3

end TauCeti.QuaternionAlgebra
