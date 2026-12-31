/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.Smooth.Dual.SesquilinearForm
public import TauCeti.RepresentationTheory.Smooth.Dual.Smoothing
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RepresentationTheory.Smooth.Dual.Annihilator
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality

/-!
# The Gelfand–Kazhdan criterion for multiplicity one

Let `G` be a Hausdorff topological group in which the compact open subgroups of pro-order invertible
in the field `k` of coefficients form a neighbourhood basis of `1`, as for `k = ℂ` and `G` locally
profinite. Let `H` be a subgroup whose elements preserve the Haar measures of `G` under right
translation, which is automatic if `G` is unimodular, `χ` a character of `H` and `τ` an
anti-automorphism of `G`. Suppose that every distribution on `G` which transforms by `χ` under left
translation by `H`, and by `χ⁻¹` under right translation, is invariant under `τ`. The criterion of
Gelfand and Kazhdan bounds the multiplicity of `χ` in the irreducible admissible representations `ρ`
of `G`, for algebraically closed `k`: if the smooth dual `ρ^∨` has a nonzero linear form `ℓ'` with
`ℓ' (ρ^∨(h) x) = χ(h)⁻¹ ℓ'(x)`, then the linear forms `ℓ` on `ρ` with `ℓ (ρ(h) v) = χ(h) ℓ(v)` form
a space of dimension at most one.

## The proof

A test function `f` turns `ℓ` into the smooth linear form `ℓ ∘ ρ(f)`, so `B(f) = ℓ' (ℓ ∘ ρ(f))` is a
distribution on `G`. It has the two equivariance properties, and is thus invariant under `τ`. Since
`ρ^∨` is irreducible, `ℓ ∘ ρ(f) = 0` if and only if `B` vanishes on all right translates of `f`,
and `B` vanishes on all left translates of `f` if and only if `ℓ' (x ∘ ρ(f)) = 0` for all
`x ∈ V^∨`. The second condition does not involve `ℓ`, and `τ` exchanges left and right translates.
So the kernel of `f ↦ ℓ ∘ ρ(f)` is the same for all `ℓ ≠ 0`. For two such forms the maps
`f ↦ ℓ ∘ ρ(f)` onto `V^∨` therefore differ by an automorphism of `ρ^∨`, which is a scalar by
Schur's lemma.

## Main results

All of them assume that `H` preserves the Haar measures of `G`, and the condition on the compact
open subgroups of `G`.

* `Representation.exists_eq_smul_of_forall_congrLeftₗ_eq`: under these conditions any two such
  linear forms `ℓ` are proportional.
* `Representation.rank_charEigenspace_dual_le_one_of_forall_congrLeftₗ_eq`: the bound for the
  dimension.
* `Representation.rank_charEigenspace_dual_le_one_of_isInvariantSesqForm`: for a unitary character
  and a representation with a nonzero invariant sesquilinear form, for instance a unitary one, no
  linear form on the smooth dual is needed.

## References

* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n,K)` where `K` is a local
  field*, in: Lie groups and their representations (Budapest, 1971), Halsted, 1975, 95–118.
* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§5 and 7.
* D. Bump, *Automorphic forms and representations*, Cambridge Studies in Advanced Mathematics 55,
  1997, §4.4.
-/

public section

open LocallyConstant Module TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
  {μ : HaarMeasureWithValues k G} (hG : HasCofinalUnitProOrder k G)

/-- `ℓ' (ℓ ∘ ρ(l_g f)) = 0` for all `g` if and only if `ℓ' (x ∘ ρ(f)) = 0` for all `x ∈ V^∨`; the
second condition does not involve `ℓ`. -/
private theorem forall_apply_smoothing_rep_eq_zero_iff [IsAdmissible ρ] (hρ : ρ.IsIrreducible)
    (hμ : μ ≠ 0) {ℓ : Dual k V} (hℓ : ℓ ≠ 0) (ℓ' : Dual k ρ.dual.smoothVectors.toSubmodule)
    (f : compactlySupported k G k) :
    (∀ g, ℓ' (ρ.smoothing μ hG ℓ (compactlySupportedRep k G G k g f)) = 0) ↔
      ∀ x : ρ.dual.smoothVectors.toSubmodule, ℓ' (ρ.smoothing μ hG (x : Dual k V) f) = 0 := by
  constructor
  · -- `x = ℓ ∘ ρ(h)`, so `x ∘ ρ(f) = ℓ ∘ ρ(h ⋆ f)`, and `h ⋆ f` is an integral of left translates
    -- of `f`
    intro h x
    obtain ⟨h', rfl⟩ := smoothing_surjective hG hρ hμ hℓ x
    have hmem := integratedAction_mem μ (compactlySupportedRep k G G k)
      (W := ⨅ g, LinearMap.ker (ℓ' ∘ₗ ρ.smoothing μ hG ℓ ∘ₗ compactlySupportedRep k G G k g))
      (fun g v hv ↦ by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hv ⊢
        exact fun g' ↦ by rw [← mul_apply_eq_comp, ← map_mul]; exact hv (g' * g))
      h' (by simpa using h)
    rw [← smoothing_convolution, ← integratedAction_regular]
    simpa using (Submodule.mem_iInf _).1 hmem 1
  · -- `ℓ ∘ ρ(g) ∘ ρ(f) = x ∘ ρ(f)` for `x = ℓ ∘ ρ(g) ∘ ρ(e)`, if `ρ(e)` fixes the vectors `ρ(f) v`
    intro h g
    obtain ⟨U₀, hU₀, h₀, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
    obtain ⟨e, he⟩ := exists_forall_integratedAction_eq_self μ ρ hG hU₀
      (isUnit_iff_ne_zero.2 (apply_toCompactOpens_ne_zero hU₀ h₀ hμ))
      ⟨(compactlySupportedRep k G G k).stabilizer f, IsSmooth.isOpen_stabilizer f⟩
    have key : ρ.smoothing μ hG ℓ (compactlySupportedRep k G G k g f) =
        ρ.smoothing μ hG (ρ.smoothing μ hG (ℓ ∘ₗ ρ g) e.toCompactlySupported : Dual k V) f := by
      ext v
      have := he _ fun u hu ↦ mem_stabilizer.1
        (le_stabilizer_integratedAction μ ρ (fun _ h ↦ mem_stabilizer.1 h) v hu)
      simp [smoothing_compactlySupportedRep, this]
    rw [key, h]

/-- `ℓ' (ℓ ∘ ρ(r_g f)) = 0` for all `g` if and only if `ℓ ∘ ρ(f) = 0`. -/
private theorem forall_apply_smoothing_rightRep_eq_zero_iff [IsAdmissible ρ]
    (hρ : ρ.IsIrreducible) (ℓ : Dual k V) {ℓ' : Dual k ρ.dual.smoothVectors.toSubmodule}
    (hℓ' : ℓ' ≠ 0) (f : compactlySupported k G k) :
    (∀ g, ℓ' (ρ.smoothing μ hG ℓ (compactlySupportedRightRep k G k g f)) = 0) ↔
      ρ.smoothing μ hG ℓ f = 0 := by
  obtain ⟨U₀, hU₀, h₀, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
  have := hρ.smoothDual hG
  simp only [smoothing_compactlySupportedRightRep hG hU₀ h₀, Units.smul_def, map_smul,
    smul_eq_zero, Units.ne_zero, false_or]
  refine ⟨fun h ↦ ?_, fun h g ↦ by rw [h, map_zero, map_zero]⟩
  by_contra h0
  exact hℓ' (LinearMap.ext_on_range
    (IsIrreducible.span_range_apply_eq_top (V := ρ.dual.smoothVectors.toSubmodule) h0)
    fun g ↦ by simpa using h g)

/-- If `ℓ` is equivariant and `τ` preserves the equivariant distributions, then `τ` carries the
kernel of `f ↦ ℓ ∘ ρ(f)` to a space of test functions which does not depend on `ℓ`. -/
private theorem smoothing_congrLeftₗ_eq_zero_iff [IsAdmissible ρ] (hρ : ρ.IsIrreducible)
    (hμ : μ ≠ 0) {H : Subgroup G} {χ : H →* kˣ}
    (hH : ∀ h : H, rightTranslation k k G (h : G) μ = μ)
    {τ : G ≃ₜ G} (hτ : ∀ x y, τ (x * y) = τ y * τ x)
    (hT : ∀ T : compactlySupported k G k →ₗ[k] k,
      (∀ (h : H) f, T (compactlySupportedRep k G G k (h : G) f) = χ h * T f) →
      (∀ (h : H) f, T (compactlySupportedRightRep k G k (h : G) f) = ((χ h)⁻¹ : kˣ) * T f) →
      ∀ f, T (compactlySupported.congrLeftₗ k k τ f) = T f)
    {ℓ' : Dual k ρ.dual.smoothVectors.toSubmodule} (hℓ' : ℓ' ≠ 0)
    (hχ' : ∀ (h : H) x, ℓ' (ρ.smoothDual (h : G) x) = ((χ h)⁻¹ : kˣ) * ℓ' x)
    {ℓ : Dual k V} (hℓ : ℓ ≠ 0) (hχ : ∀ (h : H) v, ℓ (ρ (h : G) v) = χ h * ℓ v)
    (f : compactlySupported k G k) :
    ρ.smoothing μ hG ℓ (compactlySupported.congrLeftₗ k k τ f) = 0 ↔
      ∀ x : ρ.dual.smoothVectors.toSubmodule, ℓ' (ρ.smoothing μ hG (x : Dual k V) f) = 0 := by
  have hinv := hT (ℓ' ∘ₗ ρ.smoothing μ hG ℓ) (fun h f ↦ ?_) fun h f ↦ ?_
  · rw [← forall_apply_smoothing_rightRep_eq_zero_iff hG hρ ℓ hℓ',
      ← forall_apply_smoothing_rep_eq_zero_iff hG hρ hμ hℓ,
      (inv_surjective.comp τ.surjective).forall]
    refine forall_congr' fun g ↦ ?_
    -- `τ` carries the left translate by `g` to the right translate by `τ(g)⁻¹`
    have htr : compactlySupportedRightRep k G k (τ g)⁻¹ (compactlySupported.congrLeftₗ k k τ f) =
        compactlySupported.congrLeftₗ k k τ (compactlySupportedRep k G G k g f) :=
      compactlySupported.ext fun x ↦ by
        have : τ.symm (x * (τ g)⁻¹) = g⁻¹ * τ.symm x := by
          rw [τ.symm_apply_eq, mul_inv_eq_iff_eq_mul, ← hτ, mul_inv_cancel_left,
            τ.apply_symm_apply]
        simp [this]
    simp only [LinearMap.comp_apply] at hinv
    rw [Function.comp_apply, htr, hinv]
  · have : ℓ ∘ₗ ρ (h : G) = (χ h : k) • ℓ := LinearMap.ext (hχ h)
    rw [LinearMap.comp_apply, smoothing_compactlySupportedRep, this, map_smul,
      LinearMap.smul_apply, map_smul, smul_eq_mul, LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, smoothing_compactlySupportedRightRep_of_rightTranslation_eq hG (hH h),
      hχ', LinearMap.comp_apply]

/-- **The Gelfand–Kazhdan criterion**, for two linear forms. Let `τ` be an anti-automorphism of `G`
such that every distribution `T` on `G` with `T(f(h⁻¹ ·)) = χ(h) T(f)` and
`T(f(· h)) = χ(h)⁻¹ T(f)` for `h ∈ H` is invariant under `τ`. Let `ρ` be an irreducible admissible
representation of `G` over an algebraically closed field, and let `ℓ' ≠ 0` be a linear form on its
smooth dual with `ℓ' (ρ^∨(h) x) = χ(h)⁻¹ ℓ'(x)`. Then two linear forms `ℓ₁ ≠ 0` and `ℓ₂` on `ρ` with
`ℓᵢ (ρ(h) v) = χ(h) ℓᵢ(v)` are proportional. The elements of `H` are supposed to preserve the Haar
measures of `G` under right translation; this holds for all of `G` if `G` is unimodular. The compact
open subgroups of `G` of pro-order invertible in `k` are supposed to form a neighbourhood basis of
`1`. -/
theorem exists_eq_smul_of_forall_congrLeftₗ_eq [IsAlgClosed k] [IsAdmissible ρ]
    (hG : HasCofinalUnitProOrder k G) (hρ : ρ.IsIrreducible) {H : Subgroup G} {χ : H →* kˣ}
    (hH : ∀ (h : H) (μ : HaarMeasureWithValues k G), rightTranslation k k G (h : G) μ = μ)
    {τ : G ≃ₜ G} (hτ : ∀ x y, τ (x * y) = τ y * τ x)
    (hT : ∀ T : compactlySupported k G k →ₗ[k] k,
      (∀ (h : H) f, T (compactlySupportedRep k G G k (h : G) f) = χ h * T f) →
      (∀ (h : H) f, T (compactlySupportedRightRep k G k (h : G) f) = ((χ h)⁻¹ : kˣ) * T f) →
      ∀ f, T (compactlySupported.congrLeftₗ k k τ f) = T f)
    {ℓ' : Dual k ρ.dual.smoothVectors.toSubmodule} (hℓ' : ℓ' ≠ 0)
    (hχ' : ∀ (h : H) x, ℓ' (ρ.smoothDual (h : G) x) = ((χ h)⁻¹ : kˣ) * ℓ' x)
    {ℓ₁ ℓ₂ : Dual k V} (hℓ₁ : ℓ₁ ≠ 0) (h₁ : ∀ (h : H) v, ℓ₁ (ρ (h : G) v) = χ h * ℓ₁ v)
    (h₂ : ∀ (h : H) v, ℓ₂ (ρ (h : G) v) = χ h * ℓ₂ v) : ∃ c : k, ℓ₂ = c • ℓ₁ := by
  rcases eq_or_ne ℓ₂ 0 with rfl | hℓ₂
  · exact ⟨0, (zero_smul k _).symm⟩
  obtain ⟨U₀, hU₀, h₀, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
  obtain ⟨μ, hμ⟩ : ∃ μ : HaarMeasureWithValues k G, μ ≠ 0 :=
    ⟨basisNormalized k hU₀ h₀ (), (basisNormalized k hU₀ h₀).ne_zero ()⟩
  have := hρ.smoothDual hG
  have := IsAdmissible.smoothDual (ρ := ρ) hG
  have hsurj := smoothing_surjective hG hρ hμ hℓ₁
  -- `ℓ₂ ∘ ρ(f) = A (ℓ₁ ∘ ρ(f))` for a linear endomorphism `A` of the smooth dual
  have hker : LinearMap.ker (ρ.smoothing μ hG ℓ₁) ≤ LinearMap.ker (ρ.smoothing μ hG ℓ₂) := by
    intro f hf
    obtain ⟨f, rfl⟩ := (compactlySupported.congrLeftₗ k k τ).surjective f
    rw [LinearMap.mem_ker] at hf ⊢
    rwa [smoothing_congrLeftₗ_eq_zero_iff hG hρ hμ (hH · μ) hτ hT hℓ' hχ' hℓ₂ h₂,
      ← smoothing_congrLeftₗ_eq_zero_iff hG hρ hμ (hH · μ) hτ hT hℓ' hχ' hℓ₁ h₁]
  obtain ⟨A, hA⟩ : ∃ A : ρ.dual.smoothVectors.toSubmodule →ₗ[k] ρ.dual.smoothVectors.toSubmodule,
      ∀ f, A (ρ.smoothing μ hG ℓ₁ f) = ρ.smoothing μ hG ℓ₂ f := by
    -- Naming the instance avoids a slow search for it during unification.
    let _ : AddCommGroup ρ.dual.smoothVectors.toSubmodule := Submodule.addCommGroup _
    exact ⟨(ρ.smoothing μ hG ℓ₁).liftOfSurjective hsurj ⟨ρ.smoothing μ hG ℓ₂, hker⟩,
      fun _ ↦ LinearMap.equivOfSurjective_apply hsurj hker⟩
  -- `A` commutes with `ρ^∨`, hence is a scalar
  have hAρ (g : G) (x) : A (ρ.smoothDual g x) = ρ.smoothDual g (A x) := by
    obtain ⟨f, rfl⟩ := hsurj x
    have h (ℓ : Dual k V) := (smoothing_compactlySupportedRightRep (ρ := ρ) (μ := μ) hG hU₀ h₀
      ℓ g f).symm
    simp only [inv_smul_eq_iff] at h
    rw [h, hA, h, Units.smul_def, map_smul, hA, Units.smul_def]
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible
    (V := ρ.dual.smoothVectors.toSubmodule) (ρ := ρ.smoothDual) ⟨U₀, hU₀⟩).2
      (A.intertwiningMap_of_isIntertwiningMap _ _ hAρ)
  refine ⟨c, smoothing_injective (ρ := ρ) hG hU₀
    (isUnit_iff_ne_zero.2 (apply_toCompactOpens_ne_zero hU₀ h₀ hμ)) (LinearMap.ext fun f ↦ ?_)⟩
  rw [← hA, map_smul, LinearMap.smul_apply]
  simpa using (DFunLike.congr_fun hc (ρ.smoothing μ hG ℓ₁ f)).symm

/-- **The Gelfand–Kazhdan criterion for multiplicity one.** Let `τ` be an anti-automorphism of `G`
which fixes every distribution on `G` that transforms by `χ` under left translation by `H` and by
`χ⁻¹` under right translation. Let `ρ` be an irreducible admissible representation of `G` over an
algebraically closed field whose smooth dual has a nonzero linear form `ℓ'` with
`ℓ' (ρ^∨(h) x) = χ(h)⁻¹ ℓ'(x)`. Then the linear forms `ℓ` on `ρ` with `ℓ (ρ(h) v) = χ(h) ℓ(v)`,
the eigenvectors of `H` for `χ⁻¹` in the dual of `ρ`, form a space of dimension at most one. The
elements of `H` are supposed to preserve the Haar measures of `G` under right translation, which is
automatic if `G` is unimodular, and the compact open subgroups of `G` of pro-order invertible in `k`
to form a neighbourhood basis of `1`. -/
theorem rank_charEigenspace_dual_le_one_of_forall_congrLeftₗ_eq [IsAlgClosed k] [IsAdmissible ρ]
    (hG : HasCofinalUnitProOrder k G) (hρ : ρ.IsIrreducible) {H : Subgroup G} {χ : H →* kˣ}
    (hH : ∀ (h : H) (μ : HaarMeasureWithValues k G), rightTranslation k k G (h : G) μ = μ)
    {τ : G ≃ₜ G} (hτ : ∀ x y, τ (x * y) = τ y * τ x)
    (hT : ∀ T : compactlySupported k G k →ₗ[k] k,
      (∀ (h : H) f, T (compactlySupportedRep k G G k (h : G) f) = χ h * T f) →
      (∀ (h : H) f, T (compactlySupportedRightRep k G k (h : G) f) = ((χ h)⁻¹ : kˣ) * T f) →
      ∀ f, T (compactlySupported.congrLeftₗ k k τ f) = T f)
    (hχ' : charEigenspace (dual (ρ.smoothDual.comp H.subtype)) χ ≠ ⊥) :
    Module.rank k (charEigenspace (dual (ρ.comp H.subtype)) χ⁻¹) ≤ 1 := by
  obtain ⟨ℓ', hℓ', h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ'
  rw [mem_charEigenspace_dual_iff (V := ρ.dual.smoothVectors.toSubmodule)] at hℓ'
  have := Module.Free.of_divisionRing k (charEigenspace (dual (ρ.comp H.subtype)) χ⁻¹)
  refine (rank_le_one_iff (K := k) (V := charEigenspace (dual (ρ.comp H.subtype)) χ⁻¹)).2 ?_
  have hmem (ℓ : charEigenspace (dual (ρ.comp H.subtype)) χ⁻¹) (h : H) (v : V) :
      (ℓ : Dual k V) (ρ (h : G) v) = χ h * (ℓ : Dual k V) v := by
    simpa using (mem_charEigenspace_dual_iff _ _).1 ℓ.property h v
  by_cases! h : ∃ ℓ : charEigenspace (dual (ρ.comp H.subtype)) χ⁻¹, ℓ ≠ 0
  · obtain ⟨ℓ₁, hℓ₁⟩ := h
    refine ⟨ℓ₁, fun ℓ₂ ↦ ?_⟩
    obtain ⟨c, hc⟩ := exists_eq_smul_of_forall_congrLeftₗ_eq hG hρ hH hτ hT h0 hℓ'
      (Subtype.coe_ne_coe.2 hℓ₁) (hmem ℓ₁) (hmem ℓ₂)
    exact ⟨c, Subtype.ext hc.symm⟩
  · exact ⟨0, fun ℓ ↦ ⟨0, by rw [zero_smul, h ℓ]⟩⟩

/-- **The Gelfand–Kazhdan criterion for unitary representations.** Let `τ` be an anti-automorphism
of `G` which fixes every distribution on `G` that transforms by `χ` under left translation by `H`
and by `χ⁻¹` under right translation, where `χ` is a unitary character of `H`. Let `ρ` be an
irreducible admissible representation of `G` over an algebraically closed field with a nonzero
invariant sesquilinear form. Then the linear forms `ℓ` on `ρ` with `ℓ (ρ(h) v) = χ(h) ℓ(v)` form a
space of dimension at most one. No condition on the smooth dual is needed: it is the complex
conjugate of `ρ`. The elements of `H` are supposed to preserve the Haar measures of `G` under right
translation, which is automatic if `G` is unimodular, and the compact open subgroups of `G` of
pro-order invertible in `k` to form a neighbourhood basis of `1`. -/
theorem rank_charEigenspace_dual_le_one_of_isInvariantSesqForm [StarRing k] [IsAlgClosed k]
    [IsAdmissible ρ] (hG : HasCofinalUnitProOrder k G) (hρ : ρ.IsIrreducible)
    {B : V →ₗ⋆[k] V →ₗ[k] k} (hB : IsInvariantSesqForm ρ B) (hB0 : B ≠ 0)
    {H : Subgroup G} {χ : H →* kˣ} (hχ : ∀ h, star (χ h : k) = ((χ h)⁻¹ : kˣ))
    (hH : ∀ (h : H) (μ : HaarMeasureWithValues k G), rightTranslation k k G (h : G) μ = μ)
    {τ : G ≃ₜ G} (hτ : ∀ x y, τ (x * y) = τ y * τ x)
    (hT : ∀ T : compactlySupported k G k →ₗ[k] k,
      (∀ (h : H) f, T (compactlySupportedRep k G G k (h : G) f) = χ h * T f) →
      (∀ (h : H) f, T (compactlySupportedRightRep k G k (h : G) f) = ((χ h)⁻¹ : kˣ) * T f) →
      ∀ f, T (compactlySupported.congrLeftₗ k k τ f) = T f) :
    Module.rank k (charEigenspace (dual (ρ.comp H.subtype)) χ⁻¹) ≤ 1 := by
  rcases eq_or_ne (charEigenspace (dual (ρ.comp H.subtype)) χ⁻¹) ⊥ with h | h
  · rw [h, rank_bot]
    exact zero_le_one
  refine rank_charEigenspace_dual_le_one_of_forall_congrLeftₗ_eq hG hρ hH hτ hT ?_
  obtain ⟨ℓ, hℓ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  -- `v ↦ B v` identifies `ρ` with `ρ^∨`, and `ℓ` gives the form `B v ↦ conj (ℓ v)` on `ρ^∨`
  let e := LinearEquiv.ofBijective hB.toSmoothDual (hB.toSmoothDual_bijective hρ hG hB0)
  let ℓ' : Dual k ρ.dual.smoothVectors.toSubmodule :=
    (starRingEnd k).toSemilinearMap ∘ₛₗ (ℓ ∘ₛₗ e.symm.toLinearMap)
  have hℓ' (v : V) : ℓ' (hB.toSmoothDual v) = star (ℓ v) := by
    simp [ℓ', e, LinearEquiv.ofBijective_symm_apply_apply, starRingEnd_apply]
  refine (Submodule.ne_bot_iff _).2 ⟨ℓ',
    (mem_charEigenspace_dual_iff (V := ρ.dual.smoothVectors.toSubmodule) _ _).2 fun h x ↦ ?_,
    fun h' ↦ h0 (LinearMap.ext fun v ↦ ?_)⟩
  · obtain ⟨v, rfl⟩ := e.surjective x
    have hv : ℓ (ρ (h : G) v) = χ h * ℓ v := by
      simpa using (mem_charEigenspace_dual_iff _ _).1 hℓ h v
    rw [LinearEquiv.ofBijective_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
      ← hB.toSmoothDual_equivariant, hℓ', hℓ', ← hχ, hv, star_mul']
  · rw [LinearMap.zero_apply, ← star_eq_zero, ← hℓ', h', LinearMap.zero_apply]

end Representation
