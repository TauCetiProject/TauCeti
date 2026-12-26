/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Clutching
public import TauCeti.Topology.VectorBundle.Complex.Structure
public import TauCeti.Topology.VectorBundle.Complex.TorusClutching
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Changing the complex structure of a real vector bundle

Let `V` be a real vector bundle over `B` with finite-dimensional model fibre `F`, and let `J` and
`K` be two continuous complex structures on `V`. At each point `b`, the complex-linear part of the
identity of `V b` from `J b` to `K b` is

`A b v = (v - K b (J b v)) / 2`,

and it intertwines the two structures: `A b (J b v) = K b (A b v)`. Suppose that no nonzero vector
satisfies `K b (J b v) = v`, which is exactly the injectivity of every `A b`. Then `A` is an
isomorphism of complex vector bundles from `J.Fiber` to `K.Fiber`
(`TauCeti.Bundle.ContinuousComplexStructure.complexLinearPartEquiv`), continuous on total spaces
(`TauCeti.Bundle.ContinuousComplexStructure.continuous_complexLinearPartEquiv`). So `J.Fiber` and
`K.Fiber` have the same clutching number on every sphere
(`TauCeti.Bundle.ContinuousComplexStructure.clutchingNumber_fiber_eq`) and on every map of the
torus (`TauCeti.Bundle.ContinuousComplexStructure.torusClutchingNumber_fiber_eq`): the first Chern
number of `(V, J)` on spheres and on tori does not change when `J` is replaced by such a `K`.

The hypothesis holds when `J` and `K` are tamed by a common family of bilinear forms `ω_b`, that is,
`ω_b (v, J_b v) > 0` and `ω_b (v, K_b v) > 0` for `v ≠ 0`. Indeed `K (J v) = v` gives
`K v = -J v`, and then `ω_b (v, K_b v) = -ω_b (v, J_b v)`, so `v = 0`. This is how the first Chern
number of a symplectic manifold is independent of the tame almost complex structure used to define
it. With `K = J` the hypothesis always holds, and the result says that the clutching numbers of
`J.Fiber` do not depend on its complex model fibre.

## Main definitions

* `TauCeti.Bundle.ContinuousComplexStructure.complexLinearPartEquiv`: the complex-linear part of
  the identity, as a complex-linear isomorphism `J.Fiber b ≃ K.Fiber b`.

## Main results

* `TauCeti.Bundle.ContinuousComplexStructure.continuous_complexLinearPartEquiv`: it is continuous
  on total spaces, for any complex model fibres of `J.Fiber` and `K.Fiber`.
* `TauCeti.Bundle.ContinuousComplexStructure.clutchingNumber_fiber_eq`,
  `TauCeti.Bundle.ContinuousComplexStructure.clutchingNumberHom_fiber_eq`: `J.Fiber` and `K.Fiber`
  have the same clutching numbers.
* `TauCeti.Bundle.ContinuousComplexStructure.torusClutchingNumber_fiber_eq`: `J.Fiber` and
  `K.Fiber` have the same torus clutching numbers.
* If the complex-linear parts of a continuous fibrewise linear map over `g` are bijective, then on
  every map `u` of the square which agrees on opposite edges whenever `g ∘ u` does, the torus
  clutching number on `g ∘ u` is that on `u`. This is
`TauCeti.Bundle.ContinuousComplexStructure.torusClutchingNumber_comp_of_bijective_complexLinearPart`
* `TauCeti.Bundle.ContinuousComplexStructure.continuous_complexLinearPart_totalSpace`: the
  complex-linear part of a continuous fibrewise linear map between two real vector bundles with
  complex structures is continuous on total spaces.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford (2017),
  Section 2.6 (the space of complex structures tamed by a symplectic form, and the Chern classes of
  a symplectic vector bundle).
-/

public section

noncomputable section

open Bundle Module
open scoped Topology.Homotopy

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (J K : ContinuousComplexStructure F V)

/-- The complex-linear part `v ↦ (v - K b (J b v)) / 2` of the identity of `V b`, from the complex
structure `J b` to `K b`; as a linear map it is
`TauCeti.complexLinearPart (J b) (K b) LinearMap.id`. -/
private def complexLinearPartTo (b : B) : V b →L[ℝ] V b :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (V b) - (K b).comp (J b))

private theorem complexLinearPartTo_apply (b : B) (v : V b) :
    J.complexLinearPartTo K b v = (2⁻¹ : ℝ) • (v - K b (J b v)) :=
  (rfl)

/-- The complex-linear part intertwines `J` and `K`. -/
private theorem complexLinearPartTo_apply_apply (b : B) (v : V b) :
    J.complexLinearPartTo K b (J b v) = K b (J.complexLinearPartTo K b v) := by
  simp only [complexLinearPartTo_apply, apply_apply, map_smul, map_sub, map_neg]
  module

variable [FiniteDimensional ℝ F]

/-! ### The complex-linear part of a fibrewise linear map -/

section Hom

variable {B' : Type*} [TopologicalSpace B'] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [FiniteDimensional ℝ F'] {W : B' → Type*} [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)]
  [∀ b, TopologicalSpace (W b)] [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul ℝ (W b)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]

/-- The complex-linear part `v ↦ (a v - K' (a (J v))) / 2` of a fibrewise linear map `a` over
`f : B → B'`, from the complex structure `J` to `K'`, is continuous on total spaces when `a` is. -/
theorem continuous_complexLinearPart_totalSpace (K' : ContinuousComplexStructure F' W)
    {f : B → B'} (a : ∀ b, V b →ₗ[ℝ] W (f b))
    (ha : Continuous fun q : TotalSpace F V ↦ TotalSpace.mk' F' (f q.proj) (a q.proj q.snd)) :
    Continuous fun q : TotalSpace F V ↦ TotalSpace.mk' F' (f q.proj)
      (TauCeti.complexLinearPart (J q.proj : V q.proj →ₗ[ℝ] V q.proj)
        (K' (f q.proj) : W (f q.proj) →ₗ[ℝ] W (f q.proj)) (a q.proj) q.snd) := by
  have hJc := (continuous_hom_bundle_iff fun b ↦ J b).1 J.continuous
  have hKc := (continuous_hom_bundle_iff fun b ↦ K' b).1 K'.continuous
  have hA : Continuous fun q : TotalSpace F V ↦
      TotalSpace.mk' F' (f q.proj) ((2⁻¹ : ℝ) • a q.proj q.snd) :=
    continuous_const.smul_totalSpace ha
  have hB : Continuous fun q : TotalSpace F V ↦
      TotalSpace.mk' F' (f q.proj) ((-2⁻¹ : ℝ) • K' (f q.proj) (a q.proj (J q.proj q.snd))) :=
    continuous_const.smul_totalSpace (hKc.comp (ha.comp hJc))
  refine (hA.add_totalSpace ℝ hB).congr fun q ↦ ?_
  rw [TauCeti.complexLinearPart_apply, smul_sub, sub_eq_add_neg, ← neg_smul,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]

/-- **Torus clutching numbers along the complex-linear part of a bundle map.** Let
`L b : V b → W (g b)` be real linear maps covering a continuous map `g`, continuous on total spaces,
whose complex-linear parts `v ↦ (L v - K' (L (J v))) / 2` from `J` to `K'` are bijective. These
complex-linear parts are then an isomorphism of complex vector bundles from `J.Fiber` to the
pullback of `K'.Fiber`, so on every map `u` of the square which agrees on opposite edges whenever
`g ∘ u` does, the torus clutching number of `K'.Fiber` on `g ∘ u` is that of `J.Fiber` on `u`. -/
theorem torusClutchingNumber_comp_of_bijective_complexLinearPart
    (K' : ContinuousComplexStructure F' W) (g : C(B, B')) (L : ∀ b, V b →ₗ[ℝ] W (g b))
    (hL : Continuous fun q : TotalSpace F V ↦ TotalSpace.mk' F' (g q.proj) (L q.proj q.snd))
    (hbij : ∀ b, Function.Bijective (TauCeti.complexLinearPart (J b : V b →ₗ[ℝ] V b)
      (K' (g b) : W (g b) →ₗ[ℝ] W (g b)) (L b)))
    (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
    [FiniteDimensional ℂ G'] [Fact (finrank ℝ F' = 2 * finrank ℂ G')]
    (u : C(Fin 2 → unitInterval, B))
    (hu : ((∀ t, g (u ![1, t]) = g (u ![0, t])) ∧ ∀ s, g (u ![s, 1]) = g (u ![s, 0])) →
      (∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber G' K'.Fiber (g.comp u) = torusClutchingNumber G J.Fiber u := by
  have (b : B) : T2Space (V b) := ((trivializationAt F V b).continuousLinearEquivAt ℝ b
    (mem_baseSet_trivializationAt F V b)).symm.toHomeomorph.t2Space
  have (b : B) : FiniteDimensional ℝ (V b) := ((trivializationAt F V b).continuousLinearEquivAt ℝ b
    (mem_baseSet_trivializationAt F V b)).symm.toLinearEquiv.finiteDimensional
  have (c : B') : T2Space (W c) := ((trivializationAt F' W c).continuousLinearEquivAt ℝ c
    (mem_baseSet_trivializationAt F' W c)).symm.toHomeomorph.t2Space
  let e (b : B) : V b ≃L[ℝ] W (g b) :=
    (LinearEquiv.ofBijective _ (hbij b)).toContinuousLinearEquiv
  have he (b : B) (v : V b) : e b (J b v) = K' (g b) (e b v) :=
    (isComplexLinear_complexLinearPart (LinearMap.ext fun w ↦ by simp)
      (LinearMap.ext fun w ↦ by simp) _).apply v
  exact torusClutchingNumber_map_of_continuousLinearEquiv g (J.fiberEquivOfIntertwines K' e he)
    (J.continuous_fiberEquivOfIntertwines G K' e he G'
      (J.continuous_complexLinearPart_totalSpace K' L hL)) u hu

end Hom

/-- The complex-linear part is continuous on total spaces. -/
private theorem continuous_complexLinearPartTo :
    Continuous fun q : TotalSpace F V ↦
      TotalSpace.mk' F q.proj (J.complexLinearPartTo K q.proj q.snd) :=
  (J.continuous_complexLinearPart_totalSpace K (f := id) (fun b ↦ LinearMap.id)
    continuous_id).congr fun q ↦ by
      simp [complexLinearPartTo_apply, TauCeti.complexLinearPart_apply]

section Injective

variable {J K} (h : ∀ b (v : V b), K b (J b v) = v → v = 0)
include h

omit [FiniteDimensional ℝ F] in
private theorem injective_complexLinearPartTo (b : B) :
    Function.Injective (J.complexLinearPartTo K b) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ h b v ?_
  rw [complexLinearPartTo_apply, smul_eq_zero, sub_eq_zero] at hv
  exact (hv.resolve_left (by norm_num)).symm

/-- The complex-linear part, as a real linear automorphism of `V b`. Its inverse is continuous
because `V b` is finite-dimensional: it is read in the trivialization of `V` at `b`. -/
private def complexLinearPartRealEquiv (b : B) : V b ≃L[ℝ] V b :=
  let τ := (trivializationAt F V b).continuousLinearEquivAt ℝ b
    (mem_baseSet_trivializationAt F V b)
  τ.trans ((LinearEquiv.ofInjectiveEndo
    ((τ : V b →L[ℝ] F).comp ((J.complexLinearPartTo K b).comp (τ.symm : F →L[ℝ] V b)) : F →ₗ[ℝ] F)
    (τ.injective.comp ((injective_complexLinearPartTo h b).comp
      τ.symm.injective))).toContinuousLinearEquiv.trans τ.symm)

private theorem complexLinearPartRealEquiv_apply (b : B) (v : V b) :
    complexLinearPartRealEquiv h b v = J.complexLinearPartTo K b v := by
  simp [complexLinearPartRealEquiv,
    Trivialization.symm_apply_apply_mk _ (mem_baseSet_trivializationAt F V b)]

/-- **The complex-linear part of the identity, as an isomorphism of complex vector spaces** from
`V b` with the complex structure `J b` to `V b` with the complex structure `K b`: it sends `v` to
`(v - K b (J b v)) / 2`
(`TauCeti.Bundle.ContinuousComplexStructure.fiberEquiv_complexLinearPartEquiv`). -/
def complexLinearPartEquiv (b : B) : J.Fiber b ≃L[ℂ] K.Fiber b :=
  J.fiberEquivOfIntertwines K (f := id) (complexLinearPartRealEquiv h) (fun b v ↦ by
    simp only [id_eq, complexLinearPartRealEquiv_apply, complexLinearPartTo_apply_apply]) b

private theorem complexLinearPartEquiv_apply (b : B) (v : J.Fiber b) :
    complexLinearPartEquiv h b v =
      (K.fiberEquiv b).symm (J.complexLinearPartTo K b (J.fiberEquiv b v)) :=
  (fiberEquivOfIntertwines_apply J K (f := id) _ _ b v).trans
    (congrArg (K.fiberEquiv b).symm (complexLinearPartRealEquiv_apply h b (J.fiberEquiv b v)))

/-- `TauCeti.Bundle.ContinuousComplexStructure.complexLinearPartEquiv` sends `v` to
`(v - K b (J b v)) / 2`. -/
@[simp]
theorem fiberEquiv_complexLinearPartEquiv (b : B) (v : J.Fiber b) :
    K.fiberEquiv b (complexLinearPartEquiv h b v) =
      (2⁻¹ : ℝ) • (J.fiberEquiv b v - K b (J b (J.fiberEquiv b v))) := by
  simp [complexLinearPartEquiv_apply, complexLinearPartTo_apply]

variable (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
  [FiniteDimensional ℂ G'] [Fact (finrank ℝ F = 2 * finrank ℂ G')]

/-- The complex-linear part of the identity is continuous on total spaces, for any complex model
fibres `G` of `J.Fiber` and `G'` of `K.Fiber`. -/
theorem continuous_complexLinearPartEquiv :
    Continuous fun p : TotalSpace G J.Fiber ↦
      TotalSpace.mk' G' p.proj (complexLinearPartEquiv h p.proj p.snd) :=
  J.continuous_fiberEquivOfIntertwines G K (f := id) _ _ G' <|
    (J.continuous_complexLinearPartTo K).congr fun q ↦ by
      simp only [complexLinearPartRealEquiv_apply, id_eq]

/-- **Changing the complex structure does not change the clutching number.** If no nonzero
vector satisfies `K b (J b v) = v`, then the complex vector bundles `J.Fiber` and `K.Fiber` have
the same clutching number on every sphere, for any complex model fibres `G` and `G'`. -/
theorem clutchingNumber_fiber_eq {x : B} (p : Ω^ (Fin 2) B x) :
    clutchingNumber G' K.Fiber p = clutchingNumber G J.Fiber p :=
  clutchingNumber_eq_of_continuousLinearEquiv (complexLinearPartEquiv h)
    (continuous_complexLinearPartEquiv h G G') p

/-- **Changing the complex structure does not change the clutching number homomorphism.** If no
nonzero vector satisfies `K b (J b v) = v`, then `J.Fiber` and `K.Fiber` have the same clutching
number homomorphism `π₂(B, x) → ℤ`, for any complex model fibres `G` and `G'`. -/
theorem clutchingNumberHom_fiber_eq (x : B) :
    clutchingNumberHom G' K.Fiber x = clutchingNumberHom G J.Fiber x :=
  clutchingNumberHom_eq_of_continuousLinearEquiv (complexLinearPartEquiv h)
    (continuous_complexLinearPartEquiv h G G') x

/-- **Changing the complex structure does not change the torus clutching number.** If no nonzero
vector satisfies `K b (J b v) = v`, then the complex vector bundles `J.Fiber` and `K.Fiber` have
the same torus clutching number on every map `u` of the square, for any complex model fibres `G`
and `G'`. -/
theorem torusClutchingNumber_fiber_eq (u : C(Fin 2 → unitInterval, B)) :
    torusClutchingNumber G' K.Fiber u = torusClutchingNumber G J.Fiber u :=
  torusClutchingNumber_eq_of_continuousLinearEquiv (complexLinearPartEquiv h)
    (continuous_complexLinearPartEquiv h G G') u

end Injective

section Tames

variable {J K} (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
  [FiniteDimensional ℂ G'] [Fact (finrank ℝ F = 2 * finrank ℂ G')]

/-- **The torus clutching number of a tame complex structure.** If on every fibre `V b` the
complex structures `J b` and `K b` are both tamed by a symplectic form `ω b`, then `J.Fiber` and
`K.Fiber` have the same torus clutching number on every map `u` of the square, for any complex model
fibres `G` and `G'`. -/
theorem torusClutchingNumber_fiber_eq_of_tames (ω : ∀ b, SymplecticForm (V b))
    (hJ : ∀ b, (ω b).Tames (J.almostComplexStructureAt b))
    (hK : ∀ b, (ω b).Tames (K.almostComplexStructureAt b)) (u : C(Fin 2 → unitInterval, B)) :
    torusClutchingNumber G' K.Fiber u = torusClutchingNumber G J.Fiber u := by
  refine torusClutchingNumber_fiber_eq (fun b v hv ↦ ?_) G G' u
  -- `K b (J b v) = v` gives `K b v = -J b v`, while `J b + K b` is injective.
  have hKv : K b v = -J b v := by simpa using (congrArg (K b) hv).symm
  exact SymplecticForm.Tames.injective_add (hJ b) (hK b) (by simp [hKv])

end Tames

end TauCeti.Bundle.ContinuousComplexStructure
