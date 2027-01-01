/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.RepresentationTheory.Continuous.Hom
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.Quaternion.Commutator
import TauCeti.Algebra.Quaternion.MatrixSplitting
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Group.Units.Unipotent

/-!
# Continuous representations of a split quaternion algebra over a nonarchimedean field

Let `K` be a nondiscrete nonarchimedean field and let `D` be a quaternion algebra over `K` that is
isomorphic to the algebra of `2 × 2` matrices. A continuous homomorphism from `Dˣ` to a topological
group with no small subgroups is trivial on the units of reduced norm one. In particular this holds
for a representation of `Dˣ` on a real or complex normed space that is continuous for the operator
norm, hence for every continuous finite-dimensional representation. So for an infinite-dimensional
irreducible representation of `GL₂(K)` the action can only be continuous in a weaker sense.

If `n` is a nonzero element of `D` with `n² = 0`, then `t ↦ 1 + t n` is a homomorphism from the
additive group of `K` to `Dˣ`. As `K` has arbitrarily small open subgroups, the kernel of the given
homomorphism contains `1 + t n` for some `t ≠ 0`. A normal subgroup of `Dˣ` with this property
contains the units of reduced norm one.

## Main results

* `TauCeti.QuaternionAlgebra.ker_units_map_normFormMonoidHom_le_ker_of_hasNoSmallSubgroups`: the
  statement for a group with no small subgroups.
* `TauCeti.QuaternionAlgebra.contRepresentation_apply_eq_self_of_normForm_eq_one`: the statement for
  a representation that is continuous for the operator norm.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), Proposition 2.7.
-/

public section

open scoped Quaternion Topology

namespace TauCeti.QuaternionAlgebra
open _root_.QuaternionAlgebra
variable {K : Type*} [Field K] [TopologicalSpace K] [NonarchimedeanAddGroup K]
  [(𝓝[≠] (0 : K)).NeBot] {c₁ c₂ c₃ : K} [TopologicalSpace ℍ[K,c₁,c₂,c₃]]
  [ContinuousAdd ℍ[K,c₁,c₂,c₃]] [ContinuousSMul K ℍ[K,c₁,c₂,c₃]]

/-- **A continuous homomorphism from the units of a split quaternion algebra over a nondiscrete
nonarchimedean field to a group with no small subgroups is trivial on the units of reduced norm
one.** -/
theorem ker_units_map_normFormMonoidHom_le_ker_of_hasNoSmallSubgroups
    (e : ℍ[K,c₁,c₂,c₃] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) {G : Type*} [Group G] [TopologicalSpace G]
    {f : ℍ[K,c₁,c₂,c₃]ˣ →* G} (hf : Continuous f) (hG : HasNoSmallSubgroups G) :
    (Units.map (normFormMonoidHom c₁ c₂ c₃)).ker ≤ f.ker := by
  obtain ⟨n, hn0, hn, -⟩ := exists_ne_zero_mul_self_eq_zero_of_algEquiv_matrix e
  have hc := hf.comp (Units.continuous_oneAddSMul (R := K) hn)
  obtain ⟨N, hN, hker⟩ := (f.comp
    (Units.oneAddSMul K hn)).exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups
      hc.continuousAt hG
  -- Choose a small open subgroup `U` of `K` and a nonzero element `t` of it.
  obtain ⟨U, hU⟩ := NonarchimedeanAddGroup.is_nonarchimedean (G := K) (Multiplicative.ofAdd ⁻¹' N)
    (continuous_ofAdd.continuousAt.preimage_mem_nhds hN)
  obtain ⟨t, htU, ht0⟩ := ((eventually_nhdsWithin_of_eventually_nhds U.mem_nhds_zero).and
    self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : K))
  have : IsSimpleRing ℍ[K,c₁,c₂,c₃] := .of_ringEquiv e.symm.toRingEquiv inferInstance
  have hsub : (U.toAddSubgroup.toSubgroup : Set (Multiplicative K)) ⊆ N := fun s hs ↦ by
    simpa using hU (Multiplicative.mem_toSubgroup _ s |>.1 hs)
  have ht : Multiplicative.ofAdd t ∈ U.toAddSubgroup.toSubgroup := by simpa using htU
  exact ker_units_map_normFormMonoidHom_le_of_one_add_mem (smul_ne_zero ht0 hn0) (by simp [hn])
    (hker _ hsub ht) (by rw [Units.val_oneAddSMul, toAdd_ofAdd])

/-- **A representation of the units of a split quaternion algebra over a nondiscrete nonarchimedean
field on a normed space over `ℝ` or `ℂ` that is continuous for the operator norm is trivial on the
units of reduced norm one.** -/
theorem contRepresentation_apply_eq_self_of_normForm_eq_one
    (e : ℍ[K,c₁,c₂,c₃] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) {𝕜 V : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {π : ContRepresentation 𝕜 ℍ[K,c₁,c₂,c₃]ˣ V}
    (hπ : Continuous π) {d : ℍ[K,c₁,c₂,c₃]ˣ} (hd : normForm c₁ c₂ c₃ (d : ℍ[K,c₁,c₂,c₃]) = 1)
    (x : V) : π d x = x := by
  have h := ker_units_map_normFormMonoidHom_le_ker_of_hasNoSmallSubgroups e
    (π.toUnitsContinuousMonoidHom hπ).continuous (hasNoSmallSubgroups_units _)
    ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 hd)
  simpa [ContRepresentation.toMonoidHom_apply] using congr(($(MonoidHom.mem_ker.1 h) : V →L[𝕜] V) x)

end TauCeti.QuaternionAlgebra
