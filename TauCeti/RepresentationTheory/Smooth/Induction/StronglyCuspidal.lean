/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.AveragedConstantTerm
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
public import TauCeti.RepresentationTheory.Smooth.Induction
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant

/-!
# Strongly cuspidal test functions act by zero on induced representations

Let `N ≤ P` be subgroups of a second countable locally compact Hausdorff group `G` with `N` closed,
for instance a parabolic subgroup `P` and its unipotent radical `N`, and let `σ` be a smooth
representation of `P` on which `N` acts trivially. A test function `f` on `G` is strongly cuspidal
along `N` if `∫_N f(x n y) dn = 0` for all `x, y ∈ G`. Such a function acts by zero on `Ind_P^G σ`:
for `φ` in the induced representation,

`(f · φ)(x) = ∫_G f(g) φ(x g) dg = ∫_G f(x⁻¹ g) φ(g) dg`,

and `φ` is left `N`-invariant, so the last integral factors through the integrals of
`n ↦ f(x⁻¹ n g)` over `N`. This does not need `N` or `G` to be unimodular. Hence `f` also acts by
zero on every subquotient of `Ind_P^G σ`. For the principal series of `GL₂` over a local field this
includes the one-dimensional constituents.

## Main results

* `MeasureTheory.Measure.IsStronglyCuspidal.integratedAction_indFunctor_eq_zero`: the action on the
  induced representation is zero.
* `MeasureTheory.Measure.IsStronglyCuspidal.integratedAction_eq_zero_of_subquotient`: so is the
  action on its subquotients.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
-/

public section

open CategoryTheory LocallyConstant MeasureTheory Measure Representation TauCeti
  TauCeti.HaarMeasureWithValues

universe u v w

namespace MeasureTheory.Measure.IsStronglyCuspidal

variable {𝕜 : Type u} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] {N P : Subgroup G} [IsClosed (N : Set G)] {lam : Measure N} [lam.IsHaarMeasure]
  {X : SmoothRep.{max v w} 𝕜 P} {f : compactlySupported 𝕜 G 𝕜}

/-- **A strongly cuspidal test function acts by zero on induced representations.** Let `N`
be a closed subgroup of a second countable locally compact Hausdorff group `G`, with a left Haar
measure `dn`, and let `X` be a smooth representation of a subgroup `P ⊇ N` on which `N` acts
trivially. If `∫_N f(x n y) dn = 0` for all `x, y ∈ G`, then
`f` acts by zero on `Ind_P^G X`. -/
theorem integratedAction_indFunctor_eq_zero
    (hf : lam.IsStronglyCuspidal (f : LocallyConstant G 𝕜)) (μ : Measure G) [μ.IsHaarMeasure]
    (hNP : N ≤ P) (hX : ∀ n : N, X.obj.ρ (Subgroup.inclusion hNP n) = 1) :
    integratedAction (ofMeasureRCLike 𝕜 μ) ((SmoothRep.indFunctor 𝕜 P).obj X).obj.ρ f = 0 := by
  -- It suffices to evaluate `f · φ` at `x` and to apply a linear functional `ℓ`.
  ext φ x
  refine (Module.forall_dual_apply_eq_zero_iff 𝕜 _).1 fun ℓ ↦ ?_
  let e : ((SmoothRep.indFunctor 𝕜 P).obj X).obj →ₗ[𝕜] 𝕜 :=
    ℓ ∘ₗ (LinearMap.proj x) ∘ₗ (Submodule.subtype _) ∘ₗ (Submodule.subtype _)
  have he_apply (ψ : ((SmoothRep.indFunctor 𝕜 P).obj X).obj) : e ψ = ℓ (ψ.val.val x) := by
    simp only [e, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
  have he (g : G) :
      e (((SmoothRep.indFunctor 𝕜 P).obj X).obj.ρ g φ) = ℓ (φ.val.val (x * g)) := by
    rw [he_apply, SmoothRep.indFunctor_obj_ρ_apply_val_val]
  rw [← he_apply, map_integratedAction_ofMeasureRCLike]
  -- Substitute `g ↦ x⁻¹ g`, so that the second factor is left `N`-invariant.
  simp only [he]
  rw [← integral_mul_left_eq_self _ x⁻¹]
  simp only [mul_inv_cancel_left]
  -- The inverse of the left Haar measure of `N` is a right Haar measure, which has a cutoff.
  have : LocallyCompactSpace N := IsClosed.locallyCompactSpace (s := (N : Set G)) inferInstance
  have := MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed (G := G) lam.inv
  refine integral_smul_eq_zero_of_forall_integral_smul_eq_zero (ν := lam) (fun g ↦ ?_)
    (fun n g ↦ ?_) ?_
  · simpa only [Subgroup.smul_def, smul_eq_mul, mul_assoc] using hf.integral_eq_zero x⁻¹ g
  · simpa only [hX, Subgroup.subtype_apply, Subgroup.coe_inclusion, one_apply_eq_self,
      Subgroup.smul_def, smul_eq_mul] using
        congrArg ℓ (mem_coindV.1 φ.val.property (Subgroup.inclusion hNP n) g)
  · refine ((compactlySupported.integrable μ (compactlySupported.map e
      (((SmoothRep.indFunctor 𝕜 P).obj X).obj.ρ.orbitIntegrand f φ))).comp_mul_left x⁻¹).congr
        (.of_forall fun g ↦ ?_)
    beta_reduce
    rw [compactlySupported.map_apply, orbitIntegrand_apply, map_smul, he, mul_inv_cancel_left]

/-- A strongly cuspidal test function acts by zero on every subquotient of an induced
representation, that is, on every quotient `W` of a representation `Y` that embeds into
`Ind_P^G X`. -/
theorem integratedAction_eq_zero_of_subquotient
    (hf : lam.IsStronglyCuspidal (f : LocallyConstant G 𝕜)) (μ : Measure G) [μ.IsHaarMeasure]
    (hNP : N ≤ P) (hX : ∀ n : N, X.obj.ρ (Subgroup.inclusion hNP n) = 1)
    {Y W : SmoothRep.{max v w} 𝕜 G} {i : Y ⟶ (SmoothRep.indFunctor 𝕜 P).obj X}
    (hi : Function.Injective i.hom.hom) {p : Y ⟶ W} (hp : Function.Surjective p.hom.hom) :
    integratedAction (ofMeasureRCLike 𝕜 μ) W.obj.ρ f = 0 :=
  HaarMeasureWithValues.integratedAction_eq_zero_of_subquotient
    (hf.integratedAction_indFunctor_eq_zero μ hNP hX) hi hp

end MeasureTheory.Measure.IsStronglyCuspidal
