/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.CentralCharacter
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action

/-!
# The integrated action of test functions with a central character

Let `Z` be a normal subgroup of a topological group `G`, for instance a closed subgroup of the
centre, let `A` be a commutative semiring and let `ρ` be a smooth representation of `G` on an
`A`-module `V` on which `Z` acts through a character `ω : Z →* Aˣ`. A locally constant function `f`
on `G` with `f(g z) = ω(z)⁻¹ f(g)` and compact support modulo `Z`, an element of
`LocallyConstant.compactlySupportedMod ω⁻¹`, usually does not have compact support, so it has no
integral over `G` against `g ↦ ρ(g) v`. But the function `g ↦ f(g) ρ(g) v` is invariant under right
multiplication by `Z`, so it is a test function on `G ⧸ Z`. Its integral against a Haar measure `μ`
on the group `G ⧸ Z` is the **integrated action**

`f · v = ∫_{G ⧸ Z} f(g) ρ(g) v dμ(g Z)`.

This is the action by which one defines the operators `ρ(f)` and their traces in the trace formula
with fixed central character.

## Main definitions

* `Representation.orbitIntegrandMod ρ hρ f v`: the test function `g Z ↦ f(g) • ρ(g) v` on `G ⧸ Z`.
* `TauCeti.HaarMeasureWithValues.integratedActionMod μ ρ hρ`: the integrated action, an
  `A`-bilinear map in `f` and `v`.

## Main results

* `TauCeti.HaarMeasureWithValues.map_integratedActionMod`: intertwining maps commute with the
  integrated action.
* `TauCeti.HaarMeasureWithValues.integratedActionMod_eq_zero_of_subquotient`: a function that acts
  by zero on a representation acts by zero on its subquotients.
* `TauCeti.HaarMeasureWithValues.integratedActionMod_compactlySupportedModRep`:
  `(λ_g f) · v = ρ(g) (f · v)`.
* `TauCeti.HaarMeasureWithValues.integratedActionMod_mem_invariants`: if `f` is invariant under left
  translation by `U`, then `f · v` lies in `V^U`.
* `TauCeti.HaarMeasureWithValues.integratedActionMod_charTwist`: `f` acts on the twist of `ρ` by a
  smooth character `ψ` of `G` as `ψ f` acts on `ρ`.
* `TauCeti.HaarMeasureWithValues.integratedActionMod_ofLinearCharacter`: `f` acts on a smooth
  character `η` of `G` as multiplication by `∫_{G ⧸ Z} f η dμ`.
* `TauCeti.HaarMeasureWithValues.integratedActionMod_comp_mk'`: on a representation of `G ⧸ Z`, the
  integrated action is that of the function on `G ⧸ Z` induced by `f`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.2 for the action without a central
  character.
* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
-/

public section

open Function LocallyConstant Representation TauCeti

variable {A G V W : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [AddCommMonoid V]
  [Module A V] [AddCommMonoid W] [Module A W] {Z : Subgroup G} {ω : Z →* Aˣ}

namespace Representation

omit [TopologicalSpace G] in
/-- If `Z` acts on `ρ` through `ω`, then it acts on the twist of `ρ` by `ψ` through `ω ψ|_Z`. -/
theorem charTwist_apply_eq_smul {ω' : Z →* Aˣ} {ρ : Representation A G V}
    (hρ : ∀ (z : Z) v, ρ z v = ω z • v) {ψ : G →* Aˣ} (h : ∀ z : Z, ω' z = ω z * ψ z) (z : Z)
    (v : V) : charTwist ψ ρ z v = ω' z • v := by
  rw [charTwist_apply_apply, hρ, h, mul_comm, mul_smul, ← Units.smul_def]

variable [ContinuousConstSMul G G] (ρ : Representation A G V) [ρ.IsSmooth]
  (hρ : ∀ (z : Z) v, ρ z v = ω z • v)

/-- The test function `g Z ↦ f(g) • ρ(g) v` on `G ⧸ Z`, for a representation `ρ` on which `Z` acts
through `ω` and a test function `f` with central character `ω⁻¹`, as an `A`-bilinear map in `f` and
`v`. Its integral is the integrated action of `f` on `v`. -/
def orbitIntegrandMod :
    compactlySupportedMod ω⁻¹ →ₗ[A] V →ₗ[A] compactlySupported A (G ⧸ Z) V :=
  LinearMap.mk₂ A
    (fun f v ↦
      let F : LocallyConstant G V := ⟨fun g ↦ (f : LocallyConstant G A) g • ρ g v,
        f.val.isLocallyConstant.comp₂ (ρ.isLocallyConstant_orbit v) (· • ·)⟩
      have hF : ∀ a, ∀ z ∈ Z, F (a * z) = F a := fun a z hz ↦ by
        -- Unfold the values of `F`.
        change f.val (a * z) • ρ (a * z) v = f.val a • ρ a v
        rw [compactlySupportedMod.apply_mul f ⟨z, hz⟩ a, map_mul, mul_apply_eq_comp, hρ ⟨z, hz⟩,
          Units.smul_def, map_smul, smul_smul, mul_right_comm, inv_apply, Units.inv_mul,
          one_mul]
      ⟨F.liftQuotient hF, mem_compactlySupported.2 <| hasCompactSupport_iff_isCompact_support.2 <|
        (compactlySupportedMod.isCompact_image_support f).of_isClosed_subset
          (isClopen_support _).isClosed <| support_liftQuotient F hF ▸
            Set.image_mono (support_smul_subset_left _ _)⟩)
    (fun _ _ _ ↦ by ext q; induction q using QuotientGroup.induction_on; simp [add_smul])
    (fun _ _ _ ↦ by ext q; induction q using QuotientGroup.induction_on; simp [mul_smul])
    (fun _ _ _ ↦ by ext q; induction q using QuotientGroup.induction_on; simp)
    (fun c _ _ ↦ by ext q; induction q using QuotientGroup.induction_on; simp [smul_comm c])

@[simp]
theorem orbitIntegrandMod_apply_mk (f : compactlySupportedMod ω⁻¹) (v : V) (g : G) :
    (ρ.orbitIntegrandMod hρ f v : LocallyConstant (G ⧸ Z) V) g =
      (f : LocallyConstant G A) g • ρ g v :=
  liftQuotient_mk ..

end Representation

namespace TauCeti.HaarMeasureWithValues

variable [IsTopologicalGroup G] [Z.Normal] (μ : HaarMeasureWithValues A (G ⧸ Z))
  (ρ : Representation A G V) [ρ.IsSmooth] (hρ : ∀ (z : Z) v, ρ z v = ω z • v)
  {σ : Representation A G W} [σ.IsSmooth] (hσ : ∀ (z : Z) w, σ z w = ω z • w)

/-- The **integrated action** of test functions with central character `ω⁻¹` on a smooth
representation on which `Z` acts through `ω`, `f · v = ∫_{G ⧸ Z} f(g) ρ(g) v dμ(g Z)`, an
`A`-bilinear map. -/
noncomputable def integratedActionMod : compactlySupportedMod ω⁻¹ →ₗ[A] V →ₗ[A] V :=
  (ρ.orbitIntegrandMod hρ).compr₂ μ.integral

/-- `f · v` is the integral of `g Z ↦ f(g) • ρ(g) v`. -/
theorem integratedActionMod_apply (f : compactlySupportedMod ω⁻¹) (v : V) :
    integratedActionMod μ ρ hρ f v = μ.integral (ρ.orbitIntegrandMod hρ f v) :=
  (rfl)

/-- The integrated action is additive in the Haar measure. -/
@[simp]
theorem integratedActionMod_add_measure (ν : HaarMeasureWithValues A (G ⧸ Z))
    (f : compactlySupportedMod ω⁻¹) (v : V) :
    integratedActionMod (μ + ν) ρ hρ f v =
      integratedActionMod μ ρ hρ f v + integratedActionMod ν ρ hρ f v := by
  simp only [integratedActionMod_apply, toCompactOpensAddContent_add,
    CompactOpensAddContent.integral_add_measure]

/-- The integrated action is homogeneous in the Haar measure. -/
@[simp]
theorem integratedActionMod_smul_measure (c : A) (f : compactlySupportedMod ω⁻¹) (v : V) :
    integratedActionMod (c • μ) ρ hρ f v = c • integratedActionMod μ ρ hρ f v := by
  simp only [integratedActionMod_apply, toCompactOpensAddContent_smul,
    CompactOpensAddContent.integral_smul_measure]

/-- Intertwining maps commute with the integrated action. -/
theorem map_integratedActionMod (φ : ρ.IntertwiningMap σ) (f : compactlySupportedMod ω⁻¹) (v : V) :
    φ (integratedActionMod μ ρ hρ f v) = integratedActionMod μ σ hσ f (φ v) := by
  rw [integratedActionMod_apply, integratedActionMod_apply, ← IntertwiningMap.toLinearMap_apply,
    ← CompactOpensAddContent.integral_comp_comm]
  congr 1
  ext q
  induction q using QuotientGroup.induction_on
  simp [φ.isIntertwining]

variable {μ ρ hρ} in
/-- A test function that acts by zero on `ρ` acts by zero on every subquotient of `ρ`, that is, on
every quotient `τ` of a representation `σ` that embeds into `ρ`. -/
theorem integratedActionMod_eq_zero_of_subquotient {U : Type*} [AddCommMonoid U] [Module A U]
    {τ : Representation A G U} [τ.IsSmooth] (hτ : ∀ (z : Z) u, τ z u = ω z • u)
    {f : compactlySupportedMod ω⁻¹} (hf : integratedActionMod μ ρ hρ f = 0)
    {i : σ.IntertwiningMap ρ} (hi : Injective i) {p : σ.IntertwiningMap τ}
    (hp : Surjective p) : integratedActionMod μ τ hτ f = 0 := by
  have hσ (z : Z) (w : W) : σ z w = ω z • w := hi <| by
    rw [i.isIntertwining, hρ, Units.smul_def, Units.smul_def, map_smul]
  ext u
  obtain ⟨w, rfl⟩ := hp u
  have hw : integratedActionMod μ σ hσ f w = 0 := hi <| by
    rw [map_integratedActionMod μ σ hσ hρ, map_zero, hf, LinearMap.zero_apply]
  rw [← map_integratedActionMod μ σ hσ hτ, hw, map_zero, LinearMap.zero_apply]

/-- **Twisting by a smooth character.** If `Z` acts on `ρ` through `ω`, and `ω' = ω ψ|_Z` for a
smooth character `ψ` of `G`, then a test function `f` with central character `ω'⁻¹` acts on the
twist of `ρ` by `ψ` as the test function `f ψ`, with central character `ω⁻¹`, acts on `ρ`. -/
theorem integratedActionMod_charTwist {ψ : G →* Aˣ} (hψ : IsSmoothCharacter ψ)
    [(charTwist ψ ρ).IsSmooth] {ω' : Z →* Aˣ} (h : ∀ z : Z, ω' z = ω z * ψ z)
    (f : compactlySupportedMod ω'⁻¹) :
    integratedActionMod μ (charTwist ψ ρ) (charTwist_apply_eq_smul hρ h) f =
      integratedActionMod μ ρ hρ
        (compactlySupportedMod.mulCharacter hψ (χ' := ω⁻¹) (fun z ↦ by simp [h]) f) := by
  ext v
  rw [integratedActionMod_apply, integratedActionMod_apply]
  congr 1
  ext q
  induction q using QuotientGroup.induction_on
  simp [mul_smul]

/-- On a representation of `G ⧸ Z`, a test function with trivial central character acts as the
function it induces on `G ⧸ Z`. The character `ω` through which `Z` acts is trivial when the module
is faithful; here only the function `f` is required to have trivial central character. -/
theorem integratedActionMod_comp_mk' (τ : Representation A (G ⧸ Z) V) [τ.IsSmooth]
    [IsSmooth (τ.comp (QuotientGroup.mk' Z))]
    (hτ : ∀ (z : Z) v, τ.comp (QuotientGroup.mk' Z) z v = ω z • v) (f : compactlySupportedMod ω⁻¹)
    (hf : (f : LocallyConstant G A) ∈ compactlySupportedMod (1 : Z →* Aˣ)) :
    integratedActionMod μ (τ.comp (QuotientGroup.mk' Z)) hτ f =
      integratedAction μ τ (compactlySupportedMod.toQuotient ⟨f, hf⟩) := by
  ext v
  rw [integratedActionMod_apply, integratedAction_apply]
  congr 1
  ext q
  induction q using QuotientGroup.induction_on
  simp

/-- **The action on a character.** A test function `f` acts on the one-dimensional representation
given by a smooth character `η` of `G` as multiplication by `∫_{G ⧸ Z} f η dμ`. -/
theorem integratedActionMod_ofLinearCharacter {η : G →* Aˣ} (hη : IsSmoothCharacter η)
    [(ofLinearCharacter η).IsSmooth] (h : ∀ z : Z, η z = ω z) (f : compactlySupportedMod ω⁻¹) :
    integratedActionMod μ (ofLinearCharacter η) (fun z a ↦ by simp [h, Units.smul_def]) f =
      μ.integral (compactlySupportedMod.toQuotient
        (compactlySupportedMod.mulCharacter hη (χ' := 1) (fun z ↦ by simp [h]) f)) •
          LinearMap.id := by
  ext
  simp only [integratedActionMod_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
    mul_one]
  congr 1
  ext q
  induction q using QuotientGroup.induction_on
  simp

variable [T2Space (G ⧸ Z)]

/-- **Left translation is the action of `G`.** `(λ_g f) · v = ρ(g) (f · v)`, where
`(λ_g f)(x) = f(g⁻¹ x)`. -/
theorem integratedActionMod_compactlySupportedModRep (g : G) (f : compactlySupportedMod ω⁻¹)
    (v : V) : integratedActionMod μ ρ hρ (compactlySupportedModRep ω⁻¹ g f) v =
      ρ g (integratedActionMod μ ρ hρ f v) := by
  rw [integratedActionMod_apply, integratedActionMod_apply,
    ← CompactOpensAddContent.integral_comp_comm, ← integral_compactlySupportedRep μ (g : G ⧸ Z)
      (compactlySupported.map (ρ g) (ρ.orbitIntegrandMod hρ f v))]
  congr 1
  ext q
  induction q using QuotientGroup.induction_on with | H x =>
  rw [orbitIntegrandMod_apply_mk, compactlySupportedRep_apply_coe, smul_eq_mul,
    ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, compactlySupported.map_apply,
    orbitIntegrandMod_apply_mk, map_smul, compactlySupportedModRep_apply_coe,
    ← mul_apply_eq_comp (ρ g), ← map_mul, mul_inv_cancel_left]

end TauCeti.HaarMeasureWithValues

namespace TauCeti.HaarMeasureWithValues

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module A V] {Z : Subgroup G} [Z.Normal] [T2Space (G ⧸ Z)] {ω : Z →* Aˣ}

/-- If a test function `f` with central character `ω⁻¹` is invariant under left translation by a
subgroup `U`, then `f · v` lies in the `U`-invariants `V^U`. -/
theorem integratedActionMod_mem_invariants (μ : HaarMeasureWithValues A (G ⧸ Z))
    (ρ : Representation A G V) [ρ.IsSmooth] (hρ : ∀ (z : Z) v, ρ z v = ω z • v) {U : Subgroup G}
    {f : compactlySupportedMod ω⁻¹}
    (hf : f ∈ invariants ((compactlySupportedModRep ω⁻¹).comp U.subtype)) (v : V) :
    integratedActionMod μ ρ hρ f v ∈ invariants (ρ.comp U.subtype) := fun u ↦ by
  simpa [integratedActionMod_compactlySupportedModRep] using
    congr(integratedActionMod μ ρ hρ $(hf u) v)

end TauCeti.HaarMeasureWithValues
