/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# The integrated action of the Hecke algebra on a smooth representation

Let `G` be a Hausdorff topological group, `A` a commutative semiring, `μ` an `A`-valued Haar
measure on `G` and `ρ` a smooth representation of `G` on an `A`-module `V`. For a vector `v`, the
orbit map `g ↦ ρ g v` is locally constant, since the stabilizer of `v` is open; so for a test
function `f ∈ C_c^∞(G, A)` the function `g ↦ f(g) • ρ(g) v` is locally constant with compact
support, and its integral is the **integrated action**

`f · v = ∫ f(g) ρ(g) v dμ(g)`

(`TauCeti.HaarMeasureWithValues.integratedAction`), SmoothRepresentationsOfLocalGroups SR.1.3
*hecke-module-equivalence*, the separate statement of the integrated action. It is `A`-bilinear,
and it turns convolution into composition, `(f₁ ⋆ f₂) · v = f₁ · (f₂ · v)`
(`TauCeti.HaarMeasureWithValues.integratedAction_convolution`): both sides are the integral over
`G × G` of `(x, y) ↦ f₁(y) f₂(y⁻¹x) ρ(x) v`, by Fubini's theorem and the left invariance of `μ`.
So `V` is a module over the Hecke algebra `H(G, A)`
(`TauCeti.HaarMeasureWithValues.integratedActionHom`, a non-unital algebra map to `End_A(V)`).
Left translation of the test function is the action of `G`,
`(λ_g f) · v = ρ(g) (f · v)`, and a test function invariant under left translation by `U` lands
in `V^U`. The indicator of a compact open subgroup `U` acts on `V^U` by `μ(U)`.

## Main definitions

* `TauCeti.HaarMeasureWithValues.integratedAction μ ρ`: `f · v = ∫ f(g) ρ(g) v dμ(g)`, an
  `A`-bilinear map `C_c^∞(G, A) → V → V`.
* `TauCeti.HaarMeasureWithValues.integratedActionHom μ ρ`: the same as a non-unital `A`-algebra
  map `H(G, A) →ₙₐ[A] End_A(V)`.

## Main results

* `TauCeti.HaarMeasureWithValues.integratedAction_convolution`:
  `(f₁ ⋆ f₂) · v = f₁ · (f₂ · v)`.
* `TauCeti.HaarMeasureWithValues.integratedAction_compactlySupportedRep`:
  `(λ_g f) · v = ρ(g) (f · v)`.
* `TauCeti.HaarMeasureWithValues.integratedAction_mem_invariants`: if `f` is invariant under left
  translation by a subgroup `U`, then `f · v` is `U`-invariant.
* `TauCeti.HaarMeasureWithValues.integratedAction_compactOpenIndicator_of_mem_invariants`:
  `1_U · v = μ(U) • v` for `v ∈ V^U`, `U` a compact open subgroup.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, Theorem 2 and Lemma 4, pp. 12–13.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.2, Propositions 1–2, pp. 35–37.
-/

public section

open Set Function TopologicalSpace LocallyConstant Representation

namespace TauCeti

namespace HaarMeasureWithValues

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [AddCommMonoid V]
  [Module A V]

section Orbit

variable [ContinuousMul G] (ρ : Representation A G V) [ρ.IsSmooth]

/-- The orbit map `g ↦ ρ g v` of a vector of a smooth representation is locally constant: on the
open coset `x · Stab(v)` it is constant, equal to `ρ x v`. -/
theorem isLocallyConstant_orbit (v : V) : IsLocallyConstant fun g : G => ρ g v := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(x⁻¹ * ·) ⁻¹' (ρ.stabilizer v : Set G),
    (IsSmooth.isOpen_stabilizer v).preimage (continuous_const.mul continuous_id), by simp,
    fun y hy => ?_⟩
  have hy : ρ (x⁻¹ * y) v = v := mem_stabilizer.1 hy
  rw [← mul_inv_cancel_left x y, map_mul, mul_apply_eq_comp, hy]

/-- The orbit map `g ↦ ρ g v` of a vector of a smooth representation, as a locally constant
function. -/
noncomputable def orbitLocallyConstant (v : V) : LocallyConstant G V :=
  ⟨fun g => ρ g v, isLocallyConstant_orbit ρ v⟩

@[simp]
theorem orbitLocallyConstant_apply (v : V) (g : G) : orbitLocallyConstant ρ v g = ρ g v :=
  (rfl)

end Orbit

/-- The product `x ↦ F(x) • w(x)` of a scalar test function and a locally constant vector-valued
function is a test function. -/
private noncomputable def smulLocallyConstant {X : Type*} [TopologicalSpace X]
    (F : compactlySupported A X A) (w : LocallyConstant X V) : compactlySupported A X V :=
  ⟨⟨fun x => (F : LocallyConstant X A) x • w x,
    (F : LocallyConstant X A).isLocallyConstant.comp₂ w.isLocallyConstant (· • ·)⟩,
    mem_compactlySupported.2 ((mem_compactlySupported.1 F.property).smul_right (f' := ⇑w))⟩

private theorem smulLocallyConstant_apply {X : Type*} [TopologicalSpace X]
    (F : compactlySupported A X A) (w : LocallyConstant X V) (x : X) :
    (smulLocallyConstant F w : LocallyConstant X V) x = (F : LocallyConstant X A) x • w x :=
  (rfl)

section Action

variable [ContinuousMul G] (μ : HaarMeasureWithValues A G) (ρ : Representation A G V) [ρ.IsSmooth]

/-- The test function `g ↦ f(g) • ρ(g) v` on `G`, whose integral is the integrated action
`f · v`. -/
noncomputable def orbitIntegrand (f : compactlySupported A G A) (v : V) :
    compactlySupported A G V :=
  ⟨⟨fun g => (f : LocallyConstant G A) g • ρ g v,
    (f : LocallyConstant G A).isLocallyConstant.comp₂ (isLocallyConstant_orbit ρ v) (· • ·)⟩,
    mem_compactlySupported.2
      ((mem_compactlySupported.1 f.property).smul_right (f' := fun g => ρ g v))⟩

@[simp]
theorem orbitIntegrand_apply (f : compactlySupported A G A) (v : V) (g : G) :
    (orbitIntegrand ρ f v : LocallyConstant G V) g = (f : LocallyConstant G A) g • ρ g v :=
  (rfl)

private theorem orbitIntegrand_eq (f : compactlySupported A G A) (v : V) :
    orbitIntegrand ρ f v = smulLocallyConstant f (orbitLocallyConstant ρ v) :=
  (rfl)

/-- The **integrated action** of test functions on a smooth representation,
`f · v = ∫ f(g) ρ(g) v dμ(g)`, an `A`-bilinear map. -/
noncomputable def integratedAction : compactlySupported A G A →ₗ[A] V →ₗ[A] V :=
  LinearMap.mk₂ A (fun f v => μ.integral (orbitIntegrand ρ f v))
    (fun f₁ f₂ v => by
      rw [← map_add]
      congr 1
      ext g
      simp [orbitIntegrand_apply, add_smul])
    (fun c f v => by
      rw [← map_smul]
      congr 1
      ext g
      simp [orbitIntegrand_apply, mul_smul])
    (fun f v₁ v₂ => by
      rw [← map_add]
      congr 1
      ext g
      simp [orbitIntegrand_apply])
    (fun c f v => by
      rw [← map_smul]
      congr 1
      ext g
      simp [orbitIntegrand_apply, smul_comm c])

/-- `f · v` is the integral of `g ↦ f(g) • ρ(g) v`. -/
theorem integratedAction_apply (f : compactlySupported A G A) (v : V) :
    integratedAction μ ρ f v = μ.integral (orbitIntegrand ρ f v) :=
  (rfl)

variable [T2Space G]

/-- **Left translation is the action of `G`.** `(λ_g f) · v = ρ(g) (f · v)`, where
`(λ_g f)(x) = f(g⁻¹ x)`. -/
theorem integratedAction_compactlySupportedRep (g : G) (f : compactlySupported A G A) (v : V) :
    integratedAction μ ρ (compactlySupportedRep A G G A g f) v =
      ρ g (integratedAction μ ρ f v) := by
  rw [integratedAction_apply, integratedAction_apply, ← integral_comp_comm,
    ← integral_compactlySupportedRep μ g (compactlySupported.map (ρ g) (orbitIntegrand ρ f v))]
  congr 1
  ext x
  simp only [orbitIntegrand_apply, compactlySupportedRep_apply_coe, compactlySupported.map_apply,
    map_smul, smul_eq_mul]
  rw [← mul_apply_eq_comp (ρ g) (ρ (g⁻¹ * x)) v, ← map_mul, mul_inv_cancel_left]

/-- If `f` is invariant under left translation by a subgroup `U`, then `f · v` is fixed by `U`. -/
theorem integratedAction_mem_invariants {U : Subgroup G} {f : compactlySupported A G A}
    (hf : ∀ u ∈ U, compactlySupportedRep A G G A u f = f) (v : V) (u : U) :
    ρ u (integratedAction μ ρ f v) = integratedAction μ ρ f v := by
  rw [← integratedAction_compactlySupportedRep, hf u u.property]

/-- **The indicator of a compact open subgroup acts on its invariants by its volume.** For `U` a
compact open subgroup and `v ∈ V^U`, `1_U · v = μ(U) • v`. -/
theorem integratedAction_compactOpenIndicator_of_mem_invariants (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) {v : V} (hv : ∀ u : U, ρ u v = v) :
    integratedAction μ ρ ⟨compactOpenIndicator ⟨⟨U, hU⟩, U.isOpen⟩ 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩ v = μ ⟨⟨U, hU⟩, U.isOpen⟩ • v := by
  classical
  rw [integratedAction_apply, ← integral_compactOpenIndicator]
  congr 1
  ext g
  simp only [orbitIntegrand_apply, coe_compactOpenIndicator]
  by_cases hg : g ∈ (U : Set G)
  · simp [Set.indicator_of_mem hg, hv ⟨g, hg⟩]
  · simp [Set.indicator_of_notMem hg]

end Action

variable [IsTopologicalGroup G] [T2Space G] (μ : HaarMeasureWithValues A G)
  (ρ : Representation A G V) [ρ.IsSmooth]

/-- **Convolution acts by composition.** `(f₁ ⋆ f₂) · v = f₁ · (f₂ · v)`: both sides are the
integral over `G × G` of `(x, y) ↦ f₁(y) f₂(y⁻¹x) ρ(x) v`, integrated first in `y` on the left
(Fubini) and first in `x` on the right, where the inner integral is computed by the left
invariance of `μ`. -/
theorem integratedAction_convolution (f₁ f₂ : compactlySupported A G A) (v : V) :
    integratedAction μ ρ (μ.convolution f₁ f₂) v =
      integratedAction μ ρ f₁ (integratedAction μ ρ f₂ v) := by
  let K : compactlySupported A (G × G) V := smulLocallyConstant (convolutionKernel f₁ f₂)
    ((orbitLocallyConstant ρ v).comap (ContinuousMap.fst : C(G × G, G)))
  have hL : smulLocallyConstant (μ.convolution f₁ f₂) (orbitLocallyConstant ρ v) =
      integralRight V μ K := by
    ext x
    have h := integral_comp_comm μ (LinearMap.smulRight (LinearMap.id : A →ₗ[A] A) (ρ x v))
      (compactlySupported.sliceRight A A x (convolutionKernel f₁ f₂))
    rw [LinearMap.smulRight_apply, LinearMap.id_apply] at h
    rw [integralRight_apply, smulLocallyConstant_apply, convolution_apply,
      orbitLocallyConstant_apply, ← h]
    congr 1
    ext y
    simp [K, smulLocallyConstant_apply]
  have hR : smulLocallyConstant f₁ (orbitLocallyConstant ρ (integratedAction μ ρ f₂ v)) =
      integralLeft V μ K := by
    ext y
    rw [integralLeft_apply, smulLocallyConstant_apply, orbitLocallyConstant_apply,
      ← integratedAction_compactlySupportedRep, integratedAction_apply, ← map_smul]
    congr 1
    ext x
    simp [K, smulLocallyConstant_apply, compactlySupportedRep_apply_coe, mul_smul]
  rw [integratedAction_apply, orbitIntegrand_eq, hL, integral_integralRight,
    integratedAction_apply μ ρ f₁, orbitIntegrand_eq, hR, integral_integralLeft]

/-- **Smooth representations are modules over the Hecke algebra.** The integrated action as a
non-unital `A`-algebra map `H(G, A) →ₙₐ[A] End_A(V)`. -/
noncomputable def integratedActionHom : HeckeAlgebra μ →ₙₐ[A] Module.End A V where
  toFun f := integratedAction μ ρ f.toCompactlySupported
  map_smul' c f := by
    rw [HeckeAlgebra.toCompactlySupported_smul, map_smul]
    rfl
  map_zero' := by
    rw [HeckeAlgebra.toCompactlySupported_zero, map_zero]
  map_add' f₁ f₂ := by
    rw [HeckeAlgebra.toCompactlySupported_add, map_add]
  map_mul' f₁ f₂ := LinearMap.ext fun v => by
    rw [HeckeAlgebra.toCompactlySupported_mul, integratedAction_convolution, mul_apply_eq_comp]

@[simp]
theorem integratedActionHom_apply (f : HeckeAlgebra μ) (v : V) :
    integratedActionHom μ ρ f v = integratedAction μ ρ f.toCompactlySupported v :=
  (rfl)

end HaarMeasureWithValues

end TauCeti
