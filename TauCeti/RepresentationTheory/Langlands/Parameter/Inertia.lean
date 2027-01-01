/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.RepresentationTheory.Langlands.Parameter.Basic
import TauCeti.FieldTheory.KrullTopology
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.RepresentationTheory.Langlands.LGroup.Profinite
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# Finiteness of the `G(K)`-coordinate of a Langlands parameter on inertia

Let `F` be a nonarchimedean local field with Weil group `W_F` and inertia group `I_F`, and let `G`
be an affine group of finite type over `K` with an action of `W_F`, where `K` is a normed field
whose norm is homogeneous under integer multiplication, for example `ℂ` or `ℝ`. For a Langlands
parameter `φ` with values in `G(K) ⋊ W_F`, the `G(K)`-coordinate of `φ` is trivial on an open
subgroup of `I_F`. Hence it takes finitely many values on `I_F`. The reason is that `I_F` is
profinite, while `G(K)` has no small subgroups. The action does not have to be continuous: it is
enough that `W_F` acts through finitely many automorphisms of `G`.

## Main results

* `TauCeti.Langlands.Parameter.exists_openSubgroup_inertia`: the `G(K)`-coordinate of a parameter is
  trivial on an open subgroup of inertia.
* `TauCeti.Langlands.Parameter.finite_range_inertia`: it takes finitely many values on inertia.

## References

* B. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, §2.
-/

public section

open CategoryTheory WithConv SemidirectProduct TauCeti.ClassFieldTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.Parameter

universe u

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {K : Type u} [NormedField K] [NormSMulClass ℤ K]
  {H S : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K H]
  {σ : WeilGroup F →* Aut H} [Finite σ.range]

/- The `G(K)`-coordinate of a parameter is locally constant on inertia, since inertia is
nonarchimedean and the restriction of the parameter to it is a continuous homomorphism. -/
private theorem isLocallyConstant_inertia (φ : Parameter σ S) :
    IsLocallyConstant fun τ : inertiaSubgroup F ↦ (φ (inertiaToWeil F τ, 1)).left := by
  have : NonarchimedeanGroup (Field.absoluteGaloisGroup F) := krullTopology.instNonarchimedeanGroup
  let ι : inertiaSubgroup F →ₜ* WeilGroup F :=
    ⟨inertiaToWeil F, (isOpenEmbedding_inertiaToWeil F).continuous⟩
  exact (φ.toContinuousMonoidHom.comp
    ((ContinuousMonoidHom.inl _ _).comp ι)).isLocallyConstant_left_lGroup

/-- **The `G(K)`-coordinate of a parameter has finite image on inertia.** Let `G` be of finite type
and let `K` be a normed field whose norm is homogeneous under integer multiplication, for example
`ℂ` or `ℝ`. Then the `G(K)`-coordinate of a Langlands parameter of a nonarchimedean local field
takes finitely many values on the inertia group. -/
theorem finite_range_inertia (φ : Parameter σ S) :
    (Set.range fun τ : inertiaSubgroup F ↦ (φ (inertiaToWeil F τ, 1)).left).Finite := by
  have : CompactSpace (inertiaSubgroup F) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup F).isCompact
  exact φ.isLocallyConstant_inertia.range_finite

/-- **The `G(K)`-coordinate of a parameter is trivial on an open subgroup of inertia.** Let `G` be
of finite type and let `K` be a normed field whose norm is homogeneous under integer multiplication,
for example `ℂ` or `ℝ`. Then the `G(K)`-coordinate of a Langlands parameter of a nonarchimedean
local field has the value `1` on an open subgroup of the inertia group. -/
theorem exists_openSubgroup_inertia (φ : Parameter σ S) :
    ∃ U : OpenSubgroup (inertiaSubgroup F), ∀ τ ∈ U, (φ (inertiaToWeil F τ, 1)).left = 1 := by
  let c := φ.cocycle.comap ((MonoidHom.inl _ _).comp (inertiaToWeil F))
  have hc (τ : inertiaSubgroup F) : (φ (inertiaToWeil F τ, 1)).left = c τ := by simp [c]
  have hlc : IsLocallyConstant c := funext hc ▸ φ.isLocallyConstant_inertia
  exact ⟨⟨c.ker, CrossedCocycle.isLocallyConstant_iff_isOpen_ker.mp hlc⟩, fun τ hτ ↦
    (hc τ).trans (CrossedCocycle.mem_ker.mp hτ)⟩

end TauCeti.Langlands.Parameter
