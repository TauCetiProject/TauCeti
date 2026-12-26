/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Module.Compact
import TauCeti.Topology.Algebra.Module.Finite
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Extending FG-continuous functions from a dense domain

Let `R` be a noetherian profinite ring, for instance `ℤ_ℓ`, and let `ι : D →* Γ` be a homomorphism
with dense image into a topological group. This file extends functions and homomorphisms on `D` to
FG-continuous ones on `Γ` (`TauCeti.FGContinuous`). No topology on `D` is used: the hypotheses are
about the elements `u` of `D` for which `ι u` is close to `1`.

## Main results

* `IsModuleTopology.exists_ne_zero_forall_pow_apply_sub_mem`: for an open submodule `W` of a
  finitely generated module, a common power of all automorphisms is the identity modulo `W`.
* `DenseRange.exists_fgContinuous_forall_eq`: a function on `D` with values in a finitely generated
  submodule extends if it is uniformly continuous.
* `DenseRange.exists_monoidHom_fgContinuous_comp_eq`: a homomorphism `ψ` from `D` to a finite
  algebra extends if, for each `N ≠ 0`, the elements of `D` close to `1` have the same value as an
  `N`-th power.

The extensions are unique by `TauCeti.FGContinuous.isClosed_setOf_eq`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3.
-/

public section

open Filter Topology

open TauCeti

/-- **Uniform powers of automorphisms are close to the identity.** Let `M` be a finitely generated
module over a noetherian profinite ring, with its module topology, and `W` an open submodule. There
is an `N ≠ 0` such that `u ^ N` is the identity modulo `W` for every automorphism `u` of `M`: the
module `M` has a finite quotient by a submodule of `W` on which all endomorphisms act. -/
theorem IsModuleTopology.exists_ne_zero_forall_pow_apply_sub_mem {R M : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [TopologicalSpace M]
    [IsModuleTopology R M] {W : Submodule R M} (hW : IsOpen (W : Set M)) :
    ∃ N ≠ 0, ∀ (u : (Module.End R M)ˣ) (m : M), ((u : Module.End R M) ^ N) m - m ∈ W := by
  have := Module.finitePresentation_of_finite R M
  have : ContinuousAdd M := IsModuleTopology.toContinuousAdd R M
  have : T2Space M := (eq_moduleTopology R M).symm ▸
    t2Space_moduleTopology_of_compactSpace (A := R)
  have hcpt : IsCompactModule R M := .of_finite
  have := hcpt.isTopologicalAddGroup
  have := hcpt.compactSpace
  have := (IsCompactModule.self (R := R)).isLinearTopology
  obtain ⟨U, V, hU, -, h0, hV, hUV⟩ := generalized_tube_lemma (s := {(0 : R)}) isCompact_singleton
    (t := (Set.univ : Set M)) isCompact_univ (n := (fun p : R × M ↦ p.1 • p.2) ⁻¹' W)
    (hW.preimage continuous_smul) (by rintro ⟨r, m⟩ ⟨rfl, -⟩; simp)
  obtain ⟨a, ha, haU⟩ := (IsLinearTopology.hasBasis_open_ideal (R := R)).mem_iff.1
    (hU.mem_nhds (h0 rfl))
  have haW : a • (⊤ : Submodule R M) ≤ W :=
    Submodule.smul_le.2 fun r hr m _ ↦ hUV (Set.mk_mem_prod (haU hr) (hV trivial))
  have hfin : Finite (M ⧸ a • (⊤ : Submodule R M)) :=
    AddSubgroup.quotient_finite_of_isOpen (a • (⊤ : Submodule R M)).toAddSubgroup
      (IsModuleTopology.isOpen_smul_top ha)
  have : Finite (Module.End R (M ⧸ a • (⊤ : Submodule R M))) :=
    .of_injective _ DFunLike.coe_injective
  let π : Module.End R M →* Module.End R (M ⧸ a • (⊤ : Submodule R M)) :=
    { toFun f := Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top a f)
      map_one' := Submodule.mapQ_id _
      map_mul' f g := Submodule.mapQ_comp _ _ _ g f _ _ }
  refine ⟨Nat.card (Module.End R (M ⧸ a • (⊤ : Submodule R M)))ˣ, Nat.card_pos.ne',
    fun u m ↦ haW ?_⟩
  rw [← Submodule.Quotient.eq]
  have h := congrArg Units.val (pow_card_eq_one' (x := Units.map π u))
  simp only [Units.val_pow_eq_pow_val, Units.coe_map, Units.val_one, ← map_pow] at h
  exact LinearMap.congr_fun h (Submodule.Quotient.mk m)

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
  have := Module.finitePresentation_of_finite R N
  have : ContinuousAdd N := ModuleTopology.continuousAdd R N
  have : ContinuousSMul R N := ModuleTopology.continuousSMul R N
  have : T2Space N := t2Space_moduleTopology_of_compactSpace (A := R)
  have hcpt : IsCompactModule R N := .of_finite
  have := hcpt.isTopologicalAddGroup
  have := hcpt.compactSpace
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

/-- **Extension of a homomorphism.** Let `ψ` be a homomorphism from `D` to an algebra with values in
a subalgebra `S` that is finitely generated as a module. If, for each `N ≠ 0`, each element `u` with
`ι u` close to `1` has the value `ψ u = ψ d ^ N` of an `N`-th power, then `ψ` extends to an
FG-continuous homomorphism on `Γ`. -/
theorem exists_monoidHom_fgContinuous_comp_eq {B : Type*} [CommRing R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R] [Ring B] [Algebra R B]
    (hι : DenseRange ι) {S : Subalgebra R B} (hS : S.toSubmodule.FG) {ψ : D →* B}
    (hψ : ∀ d, ψ d ∈ S)
    (h : ∀ N ≠ 0, ∀ᶠ u in comap ι (𝓝 1), ∃ d, ψ u = ψ d ^ N) :
    ∃ Ψ : Γ →* B, FGContinuous R Ψ ∧ Ψ.comp ι = ψ := by
  obtain ⟨F, hF, hFι⟩ := hι.exists_fgContinuous_forall_eq hS (f := ψ) hψ fun W hW ↦ by
    let _ : TopologicalSpace S.toSubmodule := moduleTopology R S.toSubmodule
    have : Module.Finite R S.toSubmodule := .of_fg hS
    obtain ⟨N, hN, hNW⟩ := IsModuleTopology.exists_ne_zero_forall_pow_apply_sub_mem hW
    let ψ' : D →* S := ψ.codRestrict S hψ
    let L : D →* Module.End R S := (Algebra.lmul R S).toMonoidHom.comp ψ'
    filter_upwards [h N hN] with u ⟨y, hy⟩ d
    convert hNW (L.toHomUnits y) (ψ' d) using 1
    rw [MonoidHom.coe_toHomUnits]
    refine Subtype.ext ?_
    have : ((L y ^ N) (ψ' d) : B) = ψ y ^ N * ψ d := by
      rw [← map_pow, ← map_pow ψ]
      rfl
    simp only [map_mul, hy, ← this]
    rfl
  have hT : T2Space R := inferInstance
  have hmul (x y : Γ) : F (x * y) = F x * F y := by
    have hcl : IsClosed {p : Γ × Γ | F (p.1 * p.2) = F p.1 * F p.2} :=
      (hF.comp continuous_mul).isClosed_setOf_eq
        ((hF.comp continuous_fst).mul (hF.comp continuous_snd))
    exact (hι.prodMap hι).induction_on (p := fun p ↦ F (p.1 * p.2) = F p.1 * F p.2) (x, y) hcl
      fun d ↦ by simp [← map_mul, hFι]
  refine ⟨⟨⟨F, by rw [← map_one ι, hFι, map_one]⟩, hmul⟩, hF, MonoidHom.ext hFι⟩

end DenseRange
