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
public import Mathlib.Topology.UniformSpace.DiscreteUniformity
public import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.Topology.UniformSpace.DiscreteUniformity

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

* `Module.End.isUniformInducing_coe_finiteTopology`: the embedding of `Module.End R M` in the
  product `M → M`, for the discrete uniform structure on `M`.
* `Module.End.tendsto_finiteTopology_iff`, `Module.End.hasSum_finiteTopology_iff`: convergence of
  families and of series.
* `Module.End.hasBasis_nhds_finiteTopology`: the basic neighbourhoods of `g` consist of the
  endomorphisms which agree with `g` on a finite subset of `M`.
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

/-- The uniform structure of the finite topology is that of pointwise convergence for the discrete
uniform structure on `M`. -/
theorem isUniformInducing_coe_finiteTopology [UniformSpace M] [DiscreteUniformity M] :
    IsUniformInducing fun (f : Module.End R M) x ↦ f x := by
  constructor
  rw [DiscreteUniformity.eq_bot (X := M)]
  -- `finiteUniformSpace R M` is by definition induced from the product `M → M`.
  rfl

/-- A family of endomorphisms converges to `g` in the finite topology if and only if it is
eventually equal to `g` at every element of the module. -/
theorem tendsto_finiteTopology_iff {l : Filter ι} {f : ι → Module.End R M} {g : Module.End R M} :
    Tendsto f l (𝓝 g) ↔ ∀ x, ∀ᶠ i in l, f i x = g x := by
  let _ : UniformSpace M := ⊥
  simp [isUniformInducing_coe_finiteTopology.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]

/-- The endomorphisms which agree with `g` on a finite subset of `M` form a basis of neighbourhoods
of `g` in the finite topology. For `g = 0` these are the annihilators of the finite subsets. -/
theorem hasBasis_nhds_finiteTopology (g : Module.End R M) :
    (𝓝 g).HasBasis Set.Finite fun s ↦ {f | ∀ x ∈ s, f x = g x} := by
  let _ : UniformSpace M := ⊥
  have h := (isUniformInducing_coe_finiteTopology (R := R) (M := M)).basis_uniformity
    Pi.hasBasis_uniformity_of_discreteUniformity
  exact (nhds_basis_uniformity h (x := g)).congr (fun _ ↦ .rfl) fun s _ ↦ by ext; simp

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
  exact .of_injective_continuous DFunLike.coe_injective
    isUniformInducing_coe_finiteTopology.isInducing.continuous

instance : CompleteSpace (Module.End R M) := by
  let _ : UniformSpace M := ⊥
  have : ContinuousConstSMul R M := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  rw [completeSpace_iff_isComplete_range isUniformInducing_coe_finiteTopology]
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
  exact IsUniformInducing.isUniformAddGroup (LinearMap.ltoFun R M M ℤ) <| by
    convert isUniformInducing_coe_finiteTopology (R := R) (M := M) using 1
    exact funext fun _ ↦ LinearMap.ltoFun_apply

instance : IsTopologicalRing (Module.End R M) where

/-- The finite topology is linear: the annihilators of the finite subsets of `M` are open left
ideals and form a basis of neighbourhoods of zero. -/
instance : IsLinearTopology (Module.End R M) (Module.End R M) :=
  .mk_of_hasBasis (Module.End R M)
    (s := fun s : Set M ↦
      ⨅ x ∈ s, LinearMap.ker (LinearMap.toSpanSingleton (Module.End R M) M x)) <| by
    convert hasBasis_nhds_finiteTopology (0 : Module.End R M) using 2 with s
    ext f
    simp

/-- An additive map from a group with separately continuous addition, for instance a topological
group, to the endomorphisms of a module is continuous for the finite topology if and only if the
annihilator of every element of the module is open. -/
theorem continuous_finiteTopology_iff [AddGroup S] [TopologicalSpace S] [SeparatelyContinuousAdd S]
    {F : Type*} [FunLike F S (Module.End R M)] [AddMonoidHomClass F S (Module.End R M)] (ρ : F) :
    Continuous ρ ↔ ∀ x : M, IsOpen {s | ρ s x = 0} := by
  refine ⟨fun h x ↦ isOpen_iff_mem_nhds.2 fun s hs ↦ ?_, fun h ↦
    continuous_iff_continuousAt.2 fun s ↦ tendsto_finiteTopology_iff.2 fun x ↦ ?_⟩
  · filter_upwards [tendsto_finiteTopology_iff.1 (h.tendsto s) x] with t ht
    exact ht.trans hs
  · filter_upwards [((h x).preimage (continuous_const_add (-s))).mem_nhds (by simp)] with t ht
    exact (neg_add_eq_zero.1 <| by simpa using ht).symm

end Ring

end Module.End
