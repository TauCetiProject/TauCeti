/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.Finiteness.Cardinality
import TauCeti.Topology.Algebra.Module.Compact

/-!
# Extending FG-continuous functions from a dense domain

Let `R` be a noetherian profinite ring, for instance `ℤ_ℓ`, and let `ι : D →* Γ` be a homomorphism
with dense image into a topological group. This file extends functions and homomorphisms on `D` to
FG-continuous ones on `Γ` (`TauCeti.FGContinuous`). No topology on `D` is used: the hypotheses are
about the elements `u` of `D` for which `ι u` is close to `1`.

## Main results

* `DenseRange.exists_fgContinuous_forall_eq`: a function on `D` with values in a finitely generated
  submodule extends if it is uniformly continuous.
* `DenseRange.exists_monoidHom_fgContinuous_comp_eq`: for commutative `R`, a homomorphism `ψ` from
  `D` to a finite algebra extends if, for each `N ≠ 0`, the elements of `D` close to `1` have the
  same value as an `N`-th power.

The extensions are unique by `TauCeti.FGContinuous.isClosed_eq`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3.
-/

public section

open Filter Topology

open TauCeti

namespace DenseRange

variable {R D Γ : Type*} [TopologicalSpace R] [Group D] [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] {ι : D →* Γ}

/-- **Extension of a function.** Let `f` be a function on `D` with values in a finitely generated
submodule `N`. If, for each open submodule `W` of `N`, the differences `f (u * d) - f d` lie in `W`
for all `d` as soon as `ι u` is close to `1`, then `f` extends to an FG-continuous function on
`Γ`. -/
theorem exists_fgContinuous_forall_eq {M : Type*} [Ring R] [IsTopologicalRing R] [CompactSpace R]
    [TotallyDisconnectedSpace R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    (hι : DenseRange ι) {f : D → M} {N : Submodule R M} (hN : N.FG) (hfN : ∀ d, f d ∈ N)
    (h : ∀ W : Submodule R N, IsOpen[moduleTopology R N] (W : Set N) →
      ∀ᶠ u in comap ι (𝓝 1), ∀ d, (⟨f (u * d) - f d, N.sub_mem (hfN _) (hfN _)⟩ : N) ∈ W) :
    ∃ F : Γ → M, FGContinuous R F ∧ ∀ d, F (ι d) = f d := by
  let _ : TopologicalSpace N := moduleTopology R N
  have : Module.Finite R N := .of_fg hN
  have hcpt : IsCompactModule R N := .of_isModuleTopology
  have := hcpt.isTopologicalAddGroup
  have := hcpt.compactSpace
  have := hcpt.t2Space
  have := hcpt.isLinearTopology
  let _ : UniformSpace N := IsTopologicalAddGroup.rightUniformSpace N
  let _ : UniformSpace Γ := IsTopologicalGroup.rightUniformSpace Γ
  let _ : UniformSpace D := .comap ι inferInstance
  have he : IsUniformInducing ι := ⟨rfl⟩
  let f' : D → N := fun d ↦ ⟨f d, hfN d⟩
  have hf' : UniformContinuous f' := by
    rw [UniformContinuous, uniformity_eq_comap_nhds_zero' N, tendsto_comap_iff,
      (IsLinearTopology.hasBasis_open_submodule (R := R)).tendsto_right_iff]
    intro W hW
    rw [← he.comap_uniformity, uniformity_eq_comap_nhds_one' Γ, comap_comap]
    have := h W hW
    rw [eventually_comap] at this ⊢
    refine this.mono fun g hg p hp ↦ ?_
    have := hg (p.2 * p.1⁻¹) (by simpa using hp) p.1
    simp only [inv_mul_cancel_right] at this
    simpa only [← sub_eq_add_neg] using! this
  refine ⟨fun g ↦ (((he.isDenseInducing hι).extend f' g : N) : M),
    .of_continuous (uniformContinuous_uniformly_extend he hι hf').continuous N.subtype, fun d ↦ ?_⟩
  exact congrArg Subtype.val (uniformly_extend_of_ind he hι hf' d)

/-- **Extension of a homomorphism.** Let `R` be commutative, and let `ψ` be a homomorphism from `D`
to an `R`-algebra with values in a subalgebra `S` that is finitely generated as a module. If, for
each `N ≠ 0`, each element `u` with `ι u` close to `1` has the value `ψ u = ψ d ^ N` of an `N`-th
power, then `ψ` extends to an FG-continuous homomorphism on `Γ`. -/
theorem exists_monoidHom_fgContinuous_comp_eq {B : Type*} [CommRing R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R] [Ring B] [Algebra R B]
    (hι : DenseRange ι) {S : Subalgebra R B} (hS : S.toSubmodule.FG) {ψ : D →* B}
    (hψ : ∀ d, ψ d ∈ S)
    (h : ∀ N ≠ 0, ∀ᶠ u in comap ι (𝓝 1), ∃ d, ψ u = ψ d ^ N) :
    ∃ Ψ : Γ →* B, FGContinuous R Ψ ∧ Ψ.comp ι = ψ := by
  obtain ⟨F, hF, hFι⟩ := hι.exists_fgContinuous_forall_eq hS (f := ψ) hψ fun W hW ↦ by
    let _ : TopologicalSpace S.toSubmodule := moduleTopology R S.toSubmodule
    have : Module.Finite R S.toSubmodule := .of_fg hS
    have := (IsCompactModule.of_isModuleTopology (R := R) (M := S.toSubmodule)).compactSpace
    have := IsModuleTopology.toContinuousAdd R S.toSubmodule
    have := AddSubgroup.quotient_finite_of_isOpen W.toAddSubgroup hW
    have : Finite (S.toSubmodule ⧸ W) := .of_equiv _ W.quotientAddSubgroupEquiv.toEquiv
    obtain ⟨N, hN, hNW⟩ := Module.End.exists_ne_zero_forall_pow_apply_sub_mem W
    -- The action of `D` on `S` by left multiplication through `ψ`.
    have hmem (z : D) : ∀ s ∈ S.toSubmodule, LinearMap.mulLeft R (ψ z) s ∈ S.toSubmodule := by
      simpa using fun s hs ↦ S.mul_mem (hψ z) hs
    let L : D →* Module.End R S.toSubmodule :=
      { toFun z := (LinearMap.mulLeft R (ψ z)).restrict (hmem z)
        map_one' := by ext; simp
        map_mul' y z := by ext; simp }
    have hL (z : D) (s : S.toSubmodule) : (L z s : B) = ψ z * s := by simp [L]
    filter_upwards [h N hN] with u ⟨y, hy⟩ d
    convert hNW (L.toHomUnits y) ⟨ψ d, hψ d⟩ using 1
    rw [MonoidHom.coe_toHomUnits, ← map_pow, Subtype.ext_iff, Submodule.coe_sub, hL]
    simp [hy]
  have hmul (x y : Γ) : F (x * y) = F x * F y := by
    have hcl : IsClosed {p : Γ × Γ | F (p.1 * p.2) = F p.1 * F p.2} :=
      (hF.comp continuous_mul).isClosed_eq
        ((hF.comp continuous_fst).mul (hF.comp continuous_snd))
    exact (hι.prodMap hι).induction_on (p := fun p ↦ F (p.1 * p.2) = F p.1 * F p.2) (x, y) hcl
      fun d ↦ by simp [← map_mul, hFι]
  refine ⟨⟨⟨F, by rw [← map_one ι, hFι, map_one]⟩, hmul⟩, hF, MonoidHom.ext hFι⟩

end DenseRange
