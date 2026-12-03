/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator
public import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Joint `U`-operator eigenvectors from nonvanishing exponents

An exponent `ℓ : V →ₗ[K] W` for `(C, T, ξ)` acts on `V^C` as a joint `ξ`-eigenmap for the
`U`-operators (`Representation.IsExponent.map_invariantsUOperator`). Over an arbitrary field `K`
and target `K`-module `W`, Fitting decomposition on a minimal stable subspace extracts a nonzero
joint `ξ`-eigenvector from any finite-dimensional `U_T`-stable subspace `S ≤ V^C` on which the
`U_t` commute and `ℓ` does not vanish.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean` (`New.exists_sorted_isIwahoriEigen_of_diagGL_smul`)
  and `src/Lib/General/LinearAlgebra/Eigenvalues.lean` (`New.exists_eigenvector_of_functional`).
-/

public section

namespace Representation

section LinearAlgebra
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Over any field `K`, if `f : ι → Module.End K V` preserves a finite-dimensional subspace `S ≤ V`
and commutes on `S`, and `L : V →ₗ[K] W` does not vanish on `S` and satisfies
`L (f i x) = η i • L x` on `S`, then `S` contains a nonzero joint `η`-eigenvector of `f`. -/
theorem exists_mem_ne_zero_forall_apply_eq_smul_of_linearMap {S : Submodule K V} [Module.Finite K S]
    {f : ι → Module.End K V} (hS : ∀ i, ∀ x ∈ S, f i x ∈ S)
    (hcomm : ∀ i j, ∀ x ∈ S, f i (f j x) = f j (f i x)) {η : ι → K} {L : V →ₗ[K] W}
    (hL_ne : ∃ x ∈ S, L x ≠ 0) (hL : ∀ i, ∀ x ∈ S, L (f i x) = η i • L x) :
    ∃ y ∈ S, y ≠ 0 ∧ ∀ i, f i y = η i • y := by
  let g (i : ι) : Module.End K S := (f i).restrict (hS i)
  have hg_comm : ∀ i j, Commute (g i) (g j) := fun i j ↦
    LinearMap.ext fun x ↦ Subtype.ext (hcomm i j x x.property)
  let LS : S →ₗ[K] W := L.comp S.subtype
  let P : Submodule K S → Prop := fun M ↦ (∀ i, ∀ x ∈ M, g i x ∈ M) ∧ ∃ x ∈ M, LS x ≠ 0
  obtain ⟨M₀, ⟨hM₀_stab, ⟨x₀, hx₀, hx₀_ne⟩⟩, hM₀_min⟩ := exists_minimal_of_wellFoundedLT P
    ⟨⊤, fun _ _ _ ↦ Submodule.mem_top, let ⟨x, hx, hne⟩ := hL_ne; ⟨⟨x, hx⟩, Submodule.mem_top, hne⟩⟩
  let h (i : ι) : Module.End K M₀ := (g i).restrict (hM₀_stab i)
  have hpow : ∀ i (m : ℕ) (u : M₀),
      (((h i - η i • 1) ^ m) u : S) = ((g i - η i • 1) ^ m) (u : S) := fun i m ↦ by
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ m ih => exact fun u ↦ by simp only [pow_succ', mul_apply_eq_comp]; exact ih _ ▸ rfl
  -- Fitting decomposition of `h i - η i • 1` on `M₀` forces `M₀ ≤ (g i).maxGenEigenspace (η i)`.
  have hM₀_le : ∀ i, M₀ ≤ (g i).maxGenEigenspace (η i) := fun i ↦ by
    obtain ⟨n, hn⟩ :=
      Filter.eventually_atTop.mp (LinearMap.eventually_isCompl_ker_pow_range_pow (h i - η i • 1))
    obtain ⟨k, hk, _, ⟨z, rfl⟩, hkr⟩ := Submodule.mem_sup.mp
      ((hn (n + 1) n.le_succ).codisjoint.eq_top ▸ (Submodule.mem_top : (⟨x₀, hx₀⟩ : M₀) ∈ ⊤))
    have hk_ne : LS (k : S) ≠ 0 := by
      have hrange : LS ((((h i - η i • 1) ^ (n + 1)) z : M₀) : S) = 0 := by
        rw [pow_succ', mul_apply_eq_comp]; simp [LS, h, g, hL i _ (Submodule.coe_mem _)]
      have hsum : LS (k : S) = LS x₀ := by
        rw [← add_zero (LS (k : S)), ← hrange, ← map_add, ← M₀.coe_add, hkr]
      exact hsum.symm ▸ hx₀_ne
    exact (hM₀_min (y := M₀ ⊓ (g i).maxGenEigenspace (η i))
      ⟨fun j x ⟨hxM, hxE⟩ ↦ ⟨hM₀_stab j x hxM,
        Module.End.mapsTo_maxGenEigenspace_of_comm (hg_comm i j) (η i) hxE⟩,
        ⟨k, ⟨k.property, Module.End.mem_genEigenspace.mpr ⟨n + 1, le_top, by
          rw [LinearMap.mem_ker, ← hpow, LinearMap.mem_ker.mp hk, ZeroMemClass.coe_zero]⟩⟩,
          hk_ne⟩⟩ inf_le_left).trans inf_le_right
  have : Nontrivial M₀ :=
    ⟨⟨⟨x₀, hx₀⟩, 0, fun h0 ↦ hx₀_ne ((congrArg (fun u : M₀ ↦ LS u.val) h0).trans (map_zero LS))⟩⟩
  have hh_gen : ∀ i, (h i).maxGenEigenspace (η i) = ⊤ := fun i ↦ eq_top_iff.mpr fun u _ ↦ by
    obtain ⟨m, -, hm⟩ := Module.End.mem_genEigenspace.mp (hM₀_le i u.property)
    exact Module.End.mem_genEigenspace.mpr ⟨m, le_top,
      LinearMap.mem_ker.mpr (Subtype.ext (by rw [hpow, LinearMap.mem_ker.mp hm]; rfl))⟩
  obtain ⟨χ, v, hv_ne, hv_eig⟩ := TauCeti.exists_jointEigenvector_of_pairwise_commute h
    (fun i j _ ↦ LinearMap.ext fun u ↦ Subtype.ext (congrArg (· u.val) (hg_comm i j)))
    (fun i ↦ eq_top_iff.mpr (hh_gen i ▸ le_iSup (fun μ ↦ (h i).maxGenEigenspace μ) (η i)))
  refine ⟨v.val.val, v.val.property, fun hv0 ↦ hv_ne (Subtype.ext (Subtype.ext hv0)), fun i ↦ ?_⟩
  have hχ : χ i = η i := by_contra fun hne ↦ hv_ne (Submodule.disjoint_def.mp
    ((h i).disjoint_genEigenspace hne ⊤ ⊤) v (Module.End.eigenspace_le_maxGenEigenspace (hv_eig i))
    (by simpa only [← Module.End.genEigenspace_top, hh_gen i] using Submodule.mem_top))
  exact congrArg (fun u : M₀ ↦ (u.val : V)) (Module.End.mem_eigenspace_iff.mp (hχ ▸ hv_eig i))
end LinearAlgebra

section SmoothExponent
variable {K G V W : Type*} [Field K] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ρ : Representation K G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder K C}
  {T : Submonoid G} {ξ : T →* K} {ℓ : V →ₗ[K] W}

/-- An exponent `ℓ` for `(C, T, ξ)` nonvanishing on a finite-dimensional `U_T`-stable subspace
`S ≤ V^C` with commuting `U`-operators yields a nonzero joint `ξ`-eigenvector in `S`. -/
theorem IsExponent.exists_invariantsUOperator_eigenvector (hℓ : IsExponent ρ C hC T ξ ℓ)
    {S : Submodule K (invariants (ρ.comp C.subtype))} [Module.Finite K S]
    (hS : ∀ t : T, ∀ v ∈ S, ρ.invariantsUOperator C hC t v ∈ S)
    (hcomm : ∀ s t : T, ∀ v ∈ S, ρ.invariantsUOperator C hC s (ρ.invariantsUOperator C hC t v) =
      ρ.invariantsUOperator C hC t (ρ.invariantsUOperator C hC s v))
    (hℓ_ne : ∃ v ∈ S, ℓ v ≠ 0) :
    ∃ y ∈ S, y ≠ 0 ∧ ∀ t : T, ρ.invariantsUOperator C hC t y = ξ t • y :=
  exists_mem_ne_zero_forall_apply_eq_smul_of_linearMap hS hcomm
    (L := ℓ.comp (invariants (ρ.comp C.subtype)).subtype) hℓ_ne
    (fun t v _ ↦ hℓ.map_invariantsUOperator t v)

/-- For a subrepresentation `W₀` with finite-dimensional `C`-invariants on which the `U_t` commute,
any `x ∈ W₀` with `ℓ x ≠ 0` yields a nonzero `y ∈ W₀ ∩ V^C` with `U_t y = ξ t • y` for all `t`. -/
theorem IsExponent.exists_uOperator_eigenvector_of_subrepresentation
    (hℓ : IsExponent ρ C hC T ξ ℓ) (W₀ : Subrepresentation ρ)
    [Module.Finite K (W₀.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)))]
    (hcomm : ∀ s t : T, ∀ v ∈ W₀, v ∈ invariants (ρ.comp C.subtype) →
      ρ.uOperator C hC s (ρ.uOperator C hC t v) = ρ.uOperator C hC t (ρ.uOperator C hC s v))
    {x : V} (hxW : x ∈ W₀) (hx_ne : ℓ x ≠ 0) :
    ∃ y ∈ W₀, y ≠ 0 ∧ y ∈ invariants (ρ.comp C.subtype) ∧
      ∀ t : T, ρ.uOperator C hC t y = ξ t • y := by
  obtain ⟨y, hyS, hy_ne, hy_eig⟩ := hℓ.exists_invariantsUOperator_eigenvector
    (S := W₀.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)))
    (fun t v hv ↦ by
      simpa only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
        coe_invariantsUOperator_apply, Subrepresentation.mem_toSubmodule] using
        ρ.uOperator_apply_mem_subrepresentation C hC W₀ t hv)
    (fun s t v hv ↦ Subtype.ext <| by
      simp only [coe_invariantsUOperator_apply]; exact hcomm s t v.val hv v.property)
    ⟨⟨_, smoothAverage_apply_mem_invariants (ρ.comp C.subtype) hC x⟩,
      smoothAverage_apply_mem (ρ.comp C.subtype) hC (W₀.res C.subtype) hxW,
      by rwa [hℓ.map_smoothAverage]⟩
  exact ⟨y.val, hyS, fun h0 ↦ hy_ne (Subtype.ext h0), y.property, fun t ↦ by
    simpa only [coe_invariantsUOperator_apply, SetLike.val_smul] using
      congrArg Subtype.val (hy_eig t)⟩

end SmoothExponent

section Iwahori
open Matrix
variable {R K Γ₀ V W : Type*} [Field R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {m : Type*} [Fintype m] [LinearOrder m] {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R} {ℓ : V →ₗ[R] W}

/-- At pro-`p` Iwahori level `I₁` on `GL_m(K)`, any exponent `ℓ` for `(I₁, T⁺, ξ)` nonvanishing on
a subrepresentation `W₀` with finite-dimensional `I₁`-invariants produces a nonzero `I₁`-invariant
`y ∈ W₀` with `U_t y = ξ t • y` for all dominant diagonal `t ∈ T⁺`. -/
theorem IsExponent.exists_iwahoriUOperator_eigenvector (hℓ : IsExponent ρ _ hI _ ξ ℓ)
    (W₀ : Subrepresentation ρ)
    [Module.Finite R (W₀.toSubmodule.submoduleOf (invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)))]
    {x : V} (hxW : x ∈ W₀) (hx_ne : ℓ x ≠ 0) :
    ∃ y ∈ W₀, y ≠ 0 ∧ y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) ∧
      ∀ t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m,
        ρ.uOperator _ hI t y = ξ t • y := by
  refine hℓ.exists_uOperator_eigenvector_of_subrepresentation W₀ (fun s t v _ hv ↦ ?_) hxW hx_ne
  let vK := (Valued.v (R := K)).valuationSubring.valuation
  obtain ⟨ds, -, hds⟩ := vK.mem_dominantDiagSubmonoid_iff.mp s.property
  obtain ⟨dt, -, hdt⟩ := vK.mem_dominantDiagSubmonoid_iff.mp t.property
  have hst : s * t = t * s := Subtype.ext <| by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← hds, ← hdt, ← map_mul, ← map_mul, mul_comm]
  have h1 := congrArg (fun f ↦ (f ⟨v, hv⟩ : V)) (map_mul (ρ.iwahoriUOperatorHom hI) s t)
  have h2 := congrArg (fun f ↦ (f ⟨v, hv⟩ : V)) (map_mul (ρ.iwahoriUOperatorHom hI) t s)
  simp only [mul_apply_eq_comp, coe_iwahoriUOperatorHom_apply] at h1 h2; rw [← h1, hst, h2]

end Iwahori
end Representation
