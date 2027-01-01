/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Pushforward
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RCLike
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift

/-!
# The integrated action of the Hecke algebra on a smooth representation

Let `G` be a Hausdorff topological group, `A` a commutative semiring, `μ` an `A`-valued Haar
measure on `G` and `ρ` a smooth representation of `G` on an `A`-module `V`. For a vector `v`, the
orbit map `g ↦ ρ g v` is locally constant, since the stabilizer of `v` is open; so for a test
function `f ∈ C_c^∞(G, A)` the function `g ↦ f(g) • ρ(g) v` is locally constant with compact
support, and its integral is the **integrated action**

`f · v = ∫ f(g) ρ(g) v dμ(g)`

(`TauCeti.HaarMeasureWithValues.integratedAction`). It is `A`-bilinear, it is linear in `μ`
(`TauCeti.HaarMeasureWithValues.integratedAction_add_measure` and
`TauCeti.HaarMeasureWithValues.integratedAction_smul_measure`), and it turns convolution
into composition, `(f₁ ⋆ f₂) · v = f₁ · (f₂ · v)`
(`TauCeti.HaarMeasureWithValues.integratedAction_convolution`): both sides are the integral over
`G × G` of `(x, y) ↦ f₁(y) f₂(y⁻¹x) ρ(x) v`, by Fubini's theorem and the left invariance of `μ`.
So `V` is a module over the Hecke algebra `H(G, A)`
(`TauCeti.HaarMeasureWithValues.integratedActionHom`, a non-unital algebra map to `End_A(V)`).
Left translation of the test function is the action of `G`,
`(λ_g f) · v = ρ(g) (f · v)`, and a test function invariant under left translation by `U` lands
in `V^U`, the vectors whose stabilizer contains `U`. The indicator of a compact open set `K` acts
by `μ(K)` on the vectors fixed by `K`; in particular that of a compact open subgroup `U` acts on
`V^U` by `μ(U)`.

## Main definitions

* `Representation.orbitIntegrand ρ f v`: the test function `g ↦ f(g) • ρ(g) v`, bilinear in `f`
  and `v`.
* `TauCeti.HaarMeasureWithValues.integratedAction μ ρ`: `f · v = ∫ f(g) ρ(g) v dμ(g)`, an
  `A`-bilinear map `C_c^∞(G, A) → V → V`.
* `TauCeti.HaarMeasureWithValues.integratedActionHom μ ρ`: the same as a non-unital `A`-algebra
  map `H(G, A) →ₙₐ[A] End_A(V)`.

## Main results

* `TauCeti.HaarMeasureWithValues.map_integratedAction_ofMeasureRCLike`: for a left-invariant Borel
  measure finite on compact sets and a linear map `φ` from a smooth real or complex representation
  to a Banach space, `φ (f · v)` is the Bochner integral of `g ↦ f(g) • φ (ρ(g) v)`.
* `TauCeti.HaarMeasureWithValues.integratedAction_ofMeasureRCLike_apply`: on a smooth
  real or complex Banach representation of a Hausdorff topological group, the integrated action
  for a left-invariant Borel measure finite on compact sets is given by the Bochner integral.
* `TauCeti.HaarMeasureWithValues.integratedAction_congr`: `f · v` depends only on the orbit map
  `g ↦ ρ(g) v` on the support of `f`.
* `TauCeti.HaarMeasureWithValues.integratedAction_trivial`: on a trivial representation,
  `f · v = (∫ f dμ) • v`.
* `TauCeti.HaarMeasureWithValues.integratedAction_compactlySupportedRep`,
  `TauCeti.HaarMeasureWithValues.integratedAction_compactlySupportedRightRep`,
  `TauCeti.HaarMeasureWithValues.integratedAction_compactlySupportedRightRep_eq_smul`: the action
  of the left and right translates of a test function.
* `TauCeti.HaarMeasureWithValues.integratedAction_convolution`:
  `(f₁ ⋆ f₂) · v = f₁ · (f₂ · v)`.
* `TauCeti.HaarMeasureWithValues.integratedAction_regular`: the integrated action on the
  translation representation of the test functions is left convolution.
* `TauCeti.HaarMeasureWithValues.map_integratedAction`: intertwining maps commute with the
  integrated action.
* `TauCeti.HaarMeasureWithValues.integratedAction_eq_zero_of_subquotient`: a test function that acts
  by zero on a representation acts by zero on its subquotients.
* `TauCeti.HaarMeasureWithValues.integratedAction_mem`: a submodule stable under `G` is stable
  under the integrated action.
* `TauCeti.HaarMeasureWithValues.integratedAction_eq_sum`: on the vectors fixed by an open
  subgroup, `f` acts by one finite linear combination of the operators `ρ(g)`.
* `TauCeti.HaarMeasureWithValues.integratedAction_compactlySupportedRep`:
  `(λ_g f) · v = ρ(g) (f · v)`.
* `TauCeti.HaarMeasureWithValues.map_integratedAction_of_forall_apply_eq`: a linear map constant on
  the vectors `ρ(g) v` for `g` in the support of `f` sends `f · v` to that value times `∫ f dμ`.
* `TauCeti.HaarMeasureWithValues.integratedAction_rightTranslation_conjAct`: conjugating the test
  function and right translating the Haar measure by `g` conjugates the operator `f · -` by `ρ(g)`.
* `TauCeti.HaarMeasureWithValues.le_stabilizer_integratedAction`: if `f` is invariant under left
  translation by a subgroup `U`, then `U` fixes `f · v`.
* `TauCeti.HaarMeasureWithValues.integratedAction_mem_invariants`: the same, stated as membership
  of `f · v` in the `U`-invariants `V^U`.
* `TauCeti.HaarMeasureWithValues.integratedAction_compactOpenIndicator`:
  `(1_K • a) · v = μ(K) • a • v` for `K` compact open and `v` fixed by `K`.
* `TauCeti.HaarMeasureWithValues.integratedActionHom_pushforward_congr`: the integrated action is
  transported along an isomorphism of topological groups.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, Theorem 2 and Lemma 4, pp. 12–13.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.2, Propositions 1–2, pp. 35–37.
-/

public section

open Set Function TopologicalSpace LocallyConstant Representation

namespace Representation

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [AddCommMonoid V]
  [Module A V] [ContinuousConstSMul G G] (ρ : Representation A G V) [ρ.IsSmooth]

/-- The test function `g ↦ f(g) • ρ(g) v` on `G`, whose integral is the integrated action
`f · v`, as an `A`-bilinear map in `f` and `v`. -/
def orbitIntegrand : compactlySupported A G A →ₗ[A] V →ₗ[A] compactlySupported A G V :=
  LinearMap.mk₂ A (fun f v => compactlySupported.smulLocallyConstant f (ρ.orbitLocallyConstant v))
    (fun _ _ _ => by ext; simp [add_smul])
    (fun _ _ _ => by ext; simp [mul_smul])
    (fun _ _ _ => by ext; simp)
    (fun c _ _ => by ext; simp [smul_comm c])

@[simp]
theorem orbitIntegrand_apply (f : compactlySupported A G A) (v : V) (g : G) :
    (ρ.orbitIntegrand f v : LocallyConstant G V) g = (f : LocallyConstant G A) g • ρ g v := by
  rw [orbitIntegrand, LinearMap.mk₂_apply, compactlySupported.smulLocallyConstant_apply,
    orbitLocallyConstant_apply]

end Representation

namespace TauCeti

namespace HaarMeasureWithValues

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [AddCommMonoid V]
  [Module A V]

section Action

variable [ContinuousConstSMul G G] (μ : HaarMeasureWithValues A G) (ρ : Representation A G V)
  [ρ.IsSmooth]

/-- The **integrated action** of test functions on a smooth representation,
`f · v = ∫ f(g) ρ(g) v dμ(g)`, an `A`-bilinear map. -/
noncomputable def integratedAction : compactlySupported A G A →ₗ[A] V →ₗ[A] V :=
  ρ.orbitIntegrand.compr₂ μ.integral

/-- `f · v` is the integral of `g ↦ f(g) • ρ(g) v`. -/
theorem integratedAction_apply (f : compactlySupported A G A) (v : V) :
    integratedAction μ ρ f v = μ.integral (ρ.orbitIntegrand f v) :=
  (rfl)

variable {ρ} in
/-- The vector `f · v` depends only on the orbit map `g ↦ ρ(g) v` on the support of `f`: if
`ρ(g) v = σ(g) w` for every `g` with `f(g) ≠ 0`, then `f · v` for `ρ` is `f · w` for `σ`. -/
theorem integratedAction_congr {σ : Representation A G V} [σ.IsSmooth]
    {f : compactlySupported A G A} {v w : V} (h : ∀ g ∈ support f.val, ρ g v = σ g w) :
    integratedAction μ ρ f v = integratedAction μ σ f w := by
  rw [integratedAction_apply, integratedAction_apply]
  congr 1
  ext g
  by_cases hg : f.val g = 0
  · simp [hg]
  · simp [h g hg]

/-- On a trivial representation, `f · v = (∫ f dμ) • v`. -/
@[simp]
theorem integratedAction_trivial (f : compactlySupported A G A) (v : V) :
    integratedAction μ (trivial A G V) f v = μ.integral f • v := by
  have h := μ.integral_comp_comm (LinearMap.smulRight (LinearMap.id : A →ₗ[A] A) v) f
  rw [LinearMap.smulRight_apply, LinearMap.id_apply] at h
  rw [integratedAction_apply, ← h]
  congr 1
  ext g
  simp

variable {ρ} in
/-- If a linear map `T` takes the constant value `w` on the vectors `ρ(g) v` for `g` in the support
of `f`, then `T (f · v) = (∫ f dμ) • w`. -/
theorem map_integratedAction_of_forall_apply_eq {W : Type*} [AddCommMonoid W] [Module A W]
    (T : V →ₗ[A] W) {f : compactlySupported A G A} {v : V} {w : W}
    (h : ∀ g ∈ support f.val, T (ρ g v) = w) :
    T (integratedAction μ ρ f v) = μ.integral f • w := by
  rw [← integratedAction_trivial, integratedAction_apply, integratedAction_apply,
    ← CompactOpensAddContent.integral_comp_comm]
  congr 1
  ext g
  by_cases hg : f.val g = 0
  · simp [hg]
  · simp [h g hg]

/-- The integrated action is additive in the Haar measure. -/
@[simp]
theorem integratedAction_add_measure (ν : HaarMeasureWithValues A G)
    (f : compactlySupported A G A) (v : V) :
    integratedAction (μ + ν) ρ f v = integratedAction μ ρ f v + integratedAction ν ρ f v := by
  rw [integratedAction_apply, integratedAction_apply, integratedAction_apply,
    toCompactOpensAddContent_add, CompactOpensAddContent.integral_add_measure]

/-- The integrated action is homogeneous in the Haar measure. -/
@[simp]
theorem integratedAction_smul_measure (c : A) (f : compactlySupported A G A) (v : V) :
    integratedAction (c • μ) ρ f v = c • integratedAction μ ρ f v := by
  rw [integratedAction_apply, integratedAction_apply, toCompactOpensAddContent_smul,
    CompactOpensAddContent.integral_smul_measure]

/-- The integrated action for the zero Haar measure is zero. -/
@[simp]
theorem integratedAction_zero_measure :
    integratedAction (0 : HaarMeasureWithValues A G) ρ = 0 := by
  ext f v
  simpa using integratedAction_smul_measure (0 : HaarMeasureWithValues A G) ρ 0 f v

/-- Intertwining maps commute with the integrated action. -/
theorem map_integratedAction {W : Type*} [AddCommMonoid W] [Module A W]
    {σ : Representation A G W} [σ.IsSmooth] (φ : ρ.IntertwiningMap σ)
    (f : compactlySupported A G A) (v : V) :
    φ (integratedAction μ ρ f v) = integratedAction μ σ f (φ v) := by
  rw [integratedAction_apply, integratedAction_apply, ← IntertwiningMap.toLinearMap_apply,
    ← CompactOpensAddContent.integral_comp_comm]
  congr 1
  ext g
  simp only [compactlySupported.map_apply, orbitIntegrand_apply, map_smul,
    IntertwiningMap.toLinearMap_apply, φ.isIntertwining]

variable {μ ρ} in
/-- A test function that acts by zero on `ρ` acts by zero on every subquotient of `ρ`, that is, on
every quotient `τ` of a representation `σ` that embeds into `ρ`. -/
theorem integratedAction_eq_zero_of_subquotient {W U : Type*} [AddCommMonoid W] [Module A W]
    [AddCommMonoid U] [Module A U] {σ : Representation A G W} {τ : Representation A G U}
    [σ.IsSmooth] [τ.IsSmooth] {f : compactlySupported A G A} (hf : integratedAction μ ρ f = 0)
    {i : σ.IntertwiningMap ρ} (hi : Function.Injective i) {p : σ.IntertwiningMap τ}
    (hp : Function.Surjective p) : integratedAction μ τ f = 0 := by
  ext u
  obtain ⟨w, rfl⟩ := hp u
  have hw : integratedAction μ σ f w = 0 := hi <| by
    rw [map_integratedAction, map_zero, hf, LinearMap.zero_apply]
  rw [← map_integratedAction, hw, map_zero, LinearMap.zero_apply]

/-- The integrated action on a subrepresentation is the restriction of the integrated action. -/
@[simp]
theorem coe_integratedAction_toRepresentation (W : Subrepresentation ρ)
    (f : compactlySupported A G A) (v : W.toSubmodule) :
    (integratedAction μ W.toRepresentation f v : V) = integratedAction μ ρ f v := by
  simpa using map_integratedAction μ W.toRepresentation W.subtype f v

/-- **A submodule stable under `G` is stable under the integrated action.** -/
theorem integratedAction_mem {W : Submodule A V} (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W)
    (f : compactlySupported A G A) {v : V} (hv : v ∈ W) : integratedAction μ ρ f v ∈ W :=
  coe_integratedAction_toRepresentation μ ρ ⟨W, fun g v ↦ hW g v⟩ f ⟨v, hv⟩ ▸ Subtype.property _

/-- **On the vectors fixed by an open subgroup `U`, a test function acts by one finite linear
combination of the operators `ρ(g)`.** The coefficients are those of `f · [U]` in the permutation
representation `A[G ⧸ U]`, where `[U]` is the basis vector of the coset `U`; they do not depend on
the vector or on the representation. -/
theorem integratedAction_eq_sum [SeparatelyContinuousMul G] (U : OpenSubgroup G)
    (f : compactlySupported A G A) {v : V} (hv : ∀ u ∈ U, ρ u v = v) :
    integratedAction μ ρ f v =
      (integratedAction μ (ofMulAction A G (G ⧸ (U : Subgroup G))) f
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)).coeff.sum
          fun q c ↦ c • ρ q.out v := by
  have hU : (U : Subgroup G) ≤ ρ.stabilizer v := fun u hu ↦ mem_stabilizer.2 (hv u hu)
  have h := map_integratedAction μ (ofMulAction A G (G ⧸ (U : Subgroup G)))
    (ρ.cosetLift (U : Subgroup G) v hU) f (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)
  rw [cosetLift_single, one_smul, map_one, one_apply_eq_self] at h
  rw [← h, cosetLift_apply_eq_sum]

variable [T2Space G]

/-- **Left translation is the action of `G`.** `(λ_g f) · v = ρ(g) (f · v)`, where
`(λ_g f)(x) = f(g⁻¹ x)`. -/
theorem integratedAction_compactlySupportedRep (g : G) (f : compactlySupported A G A) (v : V) :
    integratedAction μ ρ (compactlySupportedRep A G G A g f) v =
      ρ g (integratedAction μ ρ f v) := by
  rw [integratedAction_apply, integratedAction_apply, ← CompactOpensAddContent.integral_comp_comm,
    ← integral_compactlySupportedRep μ g (compactlySupported.map (ρ g) (ρ.orbitIntegrand f v))]
  congr 1
  ext x
  simp only [orbitIntegrand_apply, compactlySupportedRep_apply_coe, compactlySupported.map_apply,
    map_smul, smul_eq_mul]
  rw [← mul_apply_eq_comp (ρ g) (ρ (g⁻¹ * x)) v, ← map_mul, mul_inv_cancel_left]

/-- If `f` is invariant under left translation by a subgroup `U`, then `f · v` is fixed by `U`. -/
theorem le_stabilizer_integratedAction {U : Subgroup G} {f : compactlySupported A G A}
    (hf : ∀ u ∈ U, compactlySupportedRep A G G A u f = f) (v : V) :
    U ≤ ρ.stabilizer (integratedAction μ ρ f v) := fun u hu => by
  rw [mem_stabilizer, ← integratedAction_compactlySupportedRep, hf u hu]

/-- **An indicator acts on the vectors it fixes by its volume.** For `K` compact open and `v`
fixed by every point of `K`, `(1_K • a) · v = μ(K) • a • v`; for instance `1_U · v = μ(U) • v`
for `U` a compact open subgroup and `v ∈ V^U`. -/
theorem integratedAction_compactOpenIndicator (K : CompactOpens G) (a : A) {v : V}
    (hv : ∀ g ∈ K, ρ g v = v) :
    integratedAction μ ρ ⟨compactOpenIndicator K a, compactOpenIndicator_mem_compactlySupported K a⟩
      v = μ K • a • v := by
  rw [integratedAction_congr μ (σ := trivial A G V) (w := v), integratedAction_trivial,
    μ.integral_compactOpenIndicator, smul_assoc]
  intro g hg
  rw [coe_compactOpenIndicator] at hg
  simpa using hv g (Set.support_indicator_subset hg)

end Action

open MeasureTheory in
/-- **The integrated action as a Bochner integral.** For a linear map `φ` from a smooth
representation to a Banach space, `φ (f · v) = ∫ f(g) • φ (ρ(g) v) dm(g)`. -/
theorem map_integratedAction_ofMeasureRCLike {𝕜 V E : Type*} [RCLike 𝕜]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [AddCommMonoid V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (m : Measure G) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m]
    (ρ : Representation 𝕜 G V) [ρ.IsSmooth] (φ : V →ₗ[𝕜] E) (f : compactlySupported 𝕜 G 𝕜)
    (v : V) :
    φ (integratedAction (ofMeasureRCLike 𝕜 m) ρ f v) =
      ∫ g, (f : LocallyConstant G 𝕜) g • φ (ρ g v) ∂m := by
  rw [integratedAction_apply, ← CompactOpensAddContent.integral_comp_comm,
    integral_ofMeasureRCLike]
  simp

open MeasureTheory in
/-- For a smooth real or complex Banach representation of a Hausdorff topological group,
the integrated action of a test function for a left-invariant Borel measure finite on compact
sets is the Bochner integral of the test function times the orbit of the vector. -/
theorem integratedAction_ofMeasureRCLike_apply {𝕜 E : Type*} [RCLike 𝕜]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (m : Measure G) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m]
    (ρ : Representation 𝕜 G E) [ρ.IsSmooth] (f : compactlySupported 𝕜 G 𝕜) (v : E) :
    (ofMeasureRCLike 𝕜 m).integratedAction ρ f v =
      ∫ g, (f : LocallyConstant G 𝕜) g • ρ g v ∂m := by
  simpa only [LinearMap.id_apply] using
    map_integratedAction_ofMeasureRCLike m ρ LinearMap.id f v

variable [IsTopologicalGroup G] [T2Space G] (μ : HaarMeasureWithValues A G)
  (ρ : Representation A G V) [ρ.IsSmooth]

/-- Integrating left translations on the space of test functions gives left convolution. -/
theorem integratedAction_regular (f h : compactlySupported A G A) :
    integratedAction μ (compactlySupportedRep A G G A) f h = μ.convolution f h := by
  ext x
  let ev := (FunLike.evalLinearMap A (LocallyConstant G A) x).comp
    (compactlySupported A G A).subtype
  calc
    _ = ev (μ.integral ((compactlySupportedRep A G G A).orbitIntegrand f h)) := by
      rw [integratedAction_apply]
      simp only [ev, LinearMap.comp_apply, Submodule.subtype_apply, FunLike.evalLinearMap_apply]
    _ = _ := by
      rw [← CompactOpensAddContent.integral_comp_comm, convolution_apply]
      congr 1
      ext y
      simp [ev, orbitIntegrand_apply, convolutionKernel_apply, smul_eq_mul]

/-- **Right translation of a test function.** For `(r_g f)(x) = f(x g)` and the right translate
`(g⁻¹ • μ)(E) = μ(E g⁻¹)` of the Haar measure, `(r_g f) ·_μ v = f ·_{g⁻¹ • μ} ρ(g⁻¹) v`. -/
theorem integratedAction_compactlySupportedRightRep (g : G) (f : compactlySupported A G A) (v : V) :
    integratedAction μ ρ (compactlySupportedRightRep A G A g f) v =
      integratedAction (rightTranslation A A G g⁻¹ μ) ρ f (ρ g⁻¹ v) := by
  rw [integratedAction_apply, integratedAction_apply, integral_rightTranslation]
  congr 1
  ext x
  simp [compactlySupportedRep_apply_coe, MulOpposite.smul_eq_mul_unop, ← mul_apply_eq_comp,
    ← map_mul]

/-- **Right translation of a test function, in terms of the character `χ_G`** of right translation
of Haar measures: `(r_g f) · v = χ_G(g)⁻¹ • (f · ρ(g⁻¹) v)` for `(r_g f)(x) = f(x g)`. -/
theorem integratedAction_compactlySupportedRightRep_eq_smul {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (h₀ : HasUnitProOrder A U₀) (g : G)
    (f : compactlySupported A G A) (v : V) :
    integratedAction μ ρ (compactlySupportedRightRep A G A g f) v =
      (rightTranslationCharacter A hU₀ h₀ g)⁻¹ • integratedAction μ ρ f (ρ g⁻¹ v) := by
  rw [integratedAction_compactlySupportedRightRep, rightTranslation_apply_eq_smul hU₀ h₀,
    integratedAction_smul_measure, map_inv, Units.smul_def]

/-- **Conjugation and right translation.** For the conjugate test function
`(g • f)(x) = f(g⁻¹ x g)` and the right translate `(g • μ)(E) = μ(E g)` of the Haar measure,
`(g • f) ·_{g • μ} v = ρ(g) (f ·_μ ρ(g⁻¹) v)`. -/
theorem integratedAction_rightTranslation_conjAct (g : G) (f : compactlySupported A G A) (v : V) :
    integratedAction (rightTranslation A A G g μ) ρ
        (compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) f) v =
      ρ g (integratedAction μ ρ f (ρ g⁻¹ v)) := by
  rw [compactlySupportedRep_conjAct, integratedAction_compactlySupportedRep,
    integratedAction_compactlySupportedRightRep, inv_self_apply]

/-- **Convolution acts by composition.** `(f₁ ⋆ f₂) · v = f₁ · (f₂ · v)`. -/
theorem integratedAction_convolution (f₁ f₂ : compactlySupported A G A) (v : V) :
    integratedAction μ ρ (μ.convolution f₁ f₂) v =
      integratedAction μ ρ f₁ (integratedAction μ ρ f₂ v) := by
  -- Both sides are the integral over `G × G` of `(x, y) ↦ f₁(y) f₂(y⁻¹x) ρ(x) v`, integrated
  -- first in `y` on the left (Fubini) and first in `x` on the right, where the inner integral is
  -- computed by the left invariance of `μ`.
  let K : compactlySupported A (G × G) V :=
    compactlySupported.smulLocallyConstant (convolutionKernel f₁ f₂)
      ((ρ.orbitLocallyConstant v).comap (ContinuousMap.fst : C(G × G, G)))
  have hL : ρ.orbitIntegrand (μ.convolution f₁ f₂) v = integralRight V μ K := by
    ext x
    have h := μ.integral_comp_comm (LinearMap.smulRight (LinearMap.id : A →ₗ[A] A) (ρ x v))
      (compactlySupported.sliceRight A A x (convolutionKernel f₁ f₂))
    rw [LinearMap.smulRight_apply, LinearMap.id_apply] at h
    rw [integralRight_apply, orbitIntegrand_apply, convolution_apply, ← h]
    congr 1
    ext y
    simp [K]
  have hR : ρ.orbitIntegrand f₁ (integratedAction μ ρ f₂ v) = integralLeft V μ K := by
    ext y
    rw [integralLeft_apply, orbitIntegrand_apply, ← integratedAction_compactlySupportedRep,
      integratedAction_apply, ← map_smul]
    congr 1
    ext x
    simp [K, compactlySupportedRep_apply_coe, mul_smul]
  rw [integratedAction_apply, hL, integral_integralRight, integratedAction_apply μ ρ f₁, hR,
    integral_integralLeft]

/-- **Smooth representations are modules over the Hecke algebra.** The integrated action as a
non-unital `A`-algebra map `H(G, A) →ₙₐ[A] End_A(V)`. -/
noncomputable def integratedActionHom : HeckeAlgebra μ →ₙₐ[A] Module.End A V where
  toFun f := integratedAction μ ρ f.toCompactlySupported
  map_smul' c f := by
    rw [HeckeAlgebra.toCompactlySupported_smul, map_smul, MonoidHom.id_apply]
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

/-- **Transport of the integrated action** along an isomorphism `e : G ≃ₜ* H` of topological groups:
a function `f` in the Hecke algebra of `G` acts on the restriction of a smooth representation `ρ` of
`H` along `e` as `f ∘ e⁻¹` acts on `ρ`. -/
theorem integratedActionHom_pushforward_congr {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] (e : G ≃ₜ* H) (μ : HaarMeasureWithValues A G)
    (ρ : Representation A H V) [ρ.IsSmooth]
    (f : HeckeAlgebra μ) :
    integratedActionHom (μ.pushforward e) ρ (HeckeAlgebra.congr e μ f) =
      integratedActionHom μ (ρ.comp ((e : G ≃* H) : G →* H)) f := by
  ext v
  rw [integratedActionHom_apply, integratedActionHom_apply, integratedAction_apply,
    integratedAction_apply, integral_pushforward]
  congr 1
  ext x
  simp

end HaarMeasureWithValues

/-! ### Invariant vectors -/

namespace HaarMeasureWithValues

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module A V]
  [ContinuousConstSMul G G] [T2Space G] (μ : HaarMeasureWithValues A G) (ρ : Representation A G V)
  [ρ.IsSmooth]

/-- If a test function `f` is invariant under left translation by a subgroup `U`, then
`f · v = ∫ f(g) ρ(g) v dμ(g)` lies in the `U`-invariants `V^U`. -/
theorem integratedAction_mem_invariants {U : Subgroup G} {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRep A G G A).comp U.subtype)) (v : V) :
    integratedAction μ ρ f v ∈ invariants (ρ.comp U.subtype) := fun u ↦
  mem_stabilizer.1 (le_stabilizer_integratedAction μ ρ (fun u hu ↦ hf ⟨u, hu⟩) v u.property)

end HaarMeasureWithValues

end TauCeti
