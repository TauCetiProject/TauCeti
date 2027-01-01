/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.Topology.Algebra.LinearTopology

/-!
# The finite topology on the endomorphisms of a module

Let `M` be a module over a semiring `R`. The *finite topology* on `Module.End R M` is the topology
of pointwise convergence for the discrete topology on `M`: a family of endomorphisms `f i` converges
to `g` if, for every `x` in `M`, eventually `f i x = g x`. The annihilators of the finite subsets of
`M` are left ideals and form a basis of neighbourhoods of zero. With this topology `Module.End R M`
is a complete Hausdorff topological semiring. If `M` is a group, it is a topological ring with a
linear topology. It is the natural target for the actions of topological rings on `M` which are
*smooth*, in the sense that every `x` in `M` has an open annihilator.

The topology is a scoped instance in the namespace `FiniteTopology`, because for a topological
module `M` other topologies on `Module.End R M` are of interest.

## Main definitions

* `Module.End.finiteUniformSpace`: the uniform structure of the finite topology, a scoped instance.

## Main results

* `Module.End.tendsto_finiteTopology_iff`, `Module.End.hasSum_finiteTopology_iff`: convergence of
  families and of series.
* `Module.End.continuous_finiteTopology_iff`: a homomorphism from a topological group to
  `Module.End R M` is continuous if and only if all annihilators of elements of `M` are open.

## References

* N. Jacobson, *Structure of Rings*, AMS Colloquium Publications 37 (1956), Chapter IX, Section 6.
-/

public section

open Filter Topology

namespace Module.End

section Semiring

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- The uniform structure of pointwise convergence on the endomorphisms of a module `M`, for the
discrete uniform structure on `M`. Its topology is the finite topology. -/
@[instance_reducible]
def finiteUniformSpace : UniformSpace (Module.End R M) :=
  .comap (fun f x ↦ f x) (@Pi.uniformSpace M (fun _ ↦ M) fun _ ↦ ⊥)

scoped[FiniteTopology] attribute [instance] Module.End.finiteUniformSpace

open scoped FiniteTopology

/-- A family of endomorphisms converges to `g` in the finite topology if and only if it is
eventually equal to `g` at every element of the module. -/
theorem tendsto_finiteTopology_iff {l : Filter ι} {f : ι → Module.End R M} {g : Module.End R M} :
    Tendsto f l (𝓝 g) ↔ ∀ x, ∀ᶠ i in l, f i x = g x := by
  let _ : UniformSpace M := ⊥
  have h : IsInducing fun (f : Module.End R M) x ↦ f x := ⟨rfl⟩
  have : DiscreteTopology M := ⟨rfl⟩
  simp [h.tendsto_nhds_iff, tendsto_pi_nhds]

/-- Evaluation at an element of a module is continuous for the finite topology on the endomorphisms
and any topology on the module. -/
theorem continuous_finiteTopology_apply [TopologicalSpace M] (x : M) :
    Continuous fun f : Module.End R M ↦ f x :=
  continuous_iff_continuousAt.2 fun _ ↦
    tendsto_const_nhds.congr' <| (tendsto_finiteTopology_iff.1 tendsto_id x).mono fun _ h ↦ h.symm

/-- A series of endomorphisms converges to `g` in the finite topology if and only if, at every
element of the module, all sufficiently large finite partial sums are equal to `g`. -/
theorem hasSum_finiteTopology_iff {f : ι → Module.End R M} {g : Module.End R M} :
    HasSum f g ↔ ∀ x, ∀ᶠ s : Finset ι in atTop, ∑ i ∈ s, f i x = g x := by
  simp [HasSum, tendsto_finiteTopology_iff]

/-- A pointwise finite series of endomorphisms converges to `g` in the finite topology if and only
if `g` is its pointwise sum. -/
theorem hasSum_finiteTopology_iff_finsum {f : ι → Module.End R M} {g : Module.End R M}
    (hf : ∀ x, Function.HasFiniteSupport fun i ↦ f i x) :
    HasSum f g ↔ ∀ x, ∑ᶠ i, f i x = g x := by
  rw [hasSum_finiteTopology_iff]
  refine forall_congr' fun x ↦ ?_
  have h : ∀ᶠ s : Finset ι in atTop, ∑ i ∈ s, f i x = ∑ᶠ i, f i x := by
    filter_upwards [eventually_ge_atTop (hf x).toFinset] with s hs
    exact (finsum_eq_sum_of_support_subset _ fun i hi ↦
      hs ((hf x).mem_toFinset.2 hi)).symm
  exact ⟨fun hg ↦ (h.and hg).exists.elim fun _ hs ↦ hs.1.symm.trans hs.2,
    fun hg ↦ h.mono fun _ hs ↦ hs.trans hg⟩

instance : T2Space (Module.End R M) := by
  let _ : UniformSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have h : IsEmbedding fun (f : Module.End R M) x ↦ f x := ⟨⟨rfl⟩, DFunLike.coe_injective⟩
  exact h.t2Space

instance : CompleteSpace (Module.End R M) := by
  let _ : UniformSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have : ContinuousConstSMul R M := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have h : IsUniformInducing fun (f : Module.End R M) x ↦ f x := ⟨rfl⟩
  rw [completeSpace_iff_isComplete_range h]
  exact (LinearMap.isClosed_range_coe M M (RingHom.id R)).isComplete

instance : IsTopologicalSemiring (Module.End R M) where
  continuous_add := continuous_iff_continuousAt.2 fun ⟨f, g⟩ ↦
    tendsto_finiteTopology_iff.2 fun x ↦ by
      have hf := tendsto_finiteTopology_iff.1 (continuous_fst.tendsto (f, g)) x
      have hg := tendsto_finiteTopology_iff.1 (continuous_snd.tendsto (f, g)) x
      filter_upwards [hf, hg] with p hp hq
      simp [hp, hq]
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨f, g⟩ ↦
    tendsto_finiteTopology_iff.2 fun x ↦ by
      have hf := tendsto_finiteTopology_iff.1 (continuous_fst.tendsto (f, g)) (g x)
      have hg := tendsto_finiteTopology_iff.1 (continuous_snd.tendsto (f, g)) x
      filter_upwards [hf, hg] with p hp hq
      simp [hp, hq]

end Semiring

open scoped FiniteTopology

section Ring

variable {R M S : Type*} [Semiring R] [AddCommGroup M] [Module R M]

instance : IsUniformAddGroup (Module.End R M) := by
  let _ : UniformSpace M := ⊥
  have : DiscreteUniformity M := ⟨rfl⟩
  exact IsUniformInducing.isUniformAddGroup (LinearMap.ltoFun R M M ℤ) ⟨rfl⟩

instance : IsTopologicalRing (Module.End R M) where

/-- The finite topology is linear: the annihilators of the finite subsets of `M` are open left
ideals and form a basis of neighbourhoods of zero. -/
instance : IsLinearTopology (Module.End R M) (Module.End R M) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have h : (finiteUniformSpace R M).toTopologicalSpace =
      ⨅ x : M, TopologicalSpace.induced (LinearMap.toSpanSingleton (Module.End R M) M x)
        inferInstance :=
    -- The finite topology is by definition induced from the product topology on `M → M`.
    induced_iInf.trans (iInf_congr fun _ ↦ induced_compose)
  rw [h]
  exact .iInf fun x ↦
    let _ := TopologicalSpace.induced (LinearMap.toSpanSingleton (Module.End R M) M x) inferInstance
    (IsInducing.induced (LinearMap.toSpanSingleton (Module.End R M) M x)).isLinearTopology

/-- An additive map from a topological group to the endomorphisms of a module is continuous for the
finite topology if and only if the annihilator of every element of the module is open. -/
theorem continuous_finiteTopology_iff [AddGroup S] [TopologicalSpace S] [IsTopologicalAddGroup S]
    {F : Type*} [FunLike F S (Module.End R M)] [AddMonoidHomClass F S (Module.End R M)] (ρ : F) :
    Continuous ρ ↔ ∀ x : M, IsOpen {s | ρ s x = 0} := by
  refine ⟨fun h x ↦ isOpen_iff_mem_nhds.2 fun s hs ↦ ?_, fun h ↦
    continuous_of_continuousAt_zero ρ ?_⟩
  · filter_upwards [tendsto_finiteTopology_iff.1 (h.tendsto s) x] with t ht
    exact ht.trans hs
  · refine tendsto_finiteTopology_iff.2 fun x ↦ ?_
    filter_upwards [(h x).mem_nhds (by simp)] with s hs
    rw [map_zero, LinearMap.zero_apply, hs]

end Ring

end Module.End
