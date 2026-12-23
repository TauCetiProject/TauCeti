/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Immersion

/-!
# The jets of an analytic family in all directions at once

Let `φ : P → X(𝕜)` be a family of `𝕜`-points of a scheme `X` over `k` that is analytic at `w`. Its
jets at `w` in the directions `v ∈ P` (`TauCeti.SchemePointTopology.IsJet`) are points with values
in the dual numbers. They are the specialisations of one point `x` with values in the trivial
square-zero extension `𝕜 ⊕ P*` by the algebraic dual of `P`: the value at `x` of a regular function
`s` near `φ w` is `s (φ w) + D (s ∘ φ) (w)`, and evaluation at `v` sends it to the first-order
expansion in the direction `v`.

This describes the tangent map at a fixed point. Let `c, u : X ⟶ Y` be morphisms over `k` such that
`c ∘ φ` is an analytic immersion at `w` and `u (φ z) = c (φ (K z))` for `z` near `w`, where
`K : P → P` fixes `w` and has derivative `K'` there. Then the tangent vectors `x_v` of `x` satisfy
`u (x_v) = c (x_{K' v})`, and `v ↦ c (x_v)` is injective: on the tangent vectors `x_v`, the
derivative of `u` is that of `c` composed with `K'`. These are the tangent data of a tangent
polynomial (`TauCeti.FunctorOfPoints.IsTangentPoly`) of `c` and `u` at `φ w`.

## Main results

* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.exists_forall_isJet`: the point with values in
  `𝕜 ⊕ P*` whose specialisations are the jets.
* `TauCeti.SchemePointTopology.exists_forall_map_mapAlgHom_eq`: the tangent data of two
  morphisms at a fixed point.

## Attribution

Adapted from `New.IsJet.comp_applyₗ` and the general part of the proof of
`New.Variety.UniversalFamily.GraphClosure.isTangentPoly_localTerm_of_translate` in
`src/Lib/Shimura/IntegralModel/TowerExistence.lean` of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Module Topology Filter TrivSqZeroExt

open scoped DualNumber

universe u

namespace TauCeti.SchemePointTopology

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {P : Type u} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {φ : P → Points (R := 𝕜) f} {w : P}

/-- **The jets of an analytic family in all directions at once.** For a family `φ` analytic at `w`
there is a point `x` with values in `𝕜 ⊕ P*`, for the algebraic dual `P*` of `P`, whose image under
evaluation at `v`, `𝕜 ⊕ P* → 𝕜[ε]`, is the jet of `φ` at `w` in the direction `v`, for every
`v ∈ P`. -/
theorem IsAnalyticFamilyAt.exists_forall_isJet (hφ : IsAnalyticFamilyAt φ w) :
    ∃ x : Points (R := TrivSqZeroExt 𝕜 (Dual 𝕜 P)) f, ∀ v,
      IsJet φ w v (mapAlgHom ((TrivSqZeroExt.map (Dual.eval 𝕜 P v)).restrictScalars k) x) := by
  obtain ⟨U, hU, hw, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := (φ w).val (closedPoint 𝕜)) (U := ⊤) trivial
  have hd (s : Γ(X, U)) : DifferentiableAt 𝕜 (fun z ↦ (φ z).val.sectionValue s) w :=
    (isAnalyticFamilyAt_iff.1 hφ U hw s).differentiableAt
  -- An element of `𝕜 ⊕ P*` is determined by its images `e v` under the evaluations at `v ∈ P`.
  let e (v : P) : TrivSqZeroExt 𝕜 (Dual 𝕜 P) →ₐ[𝕜] 𝕜[ε] := TrivSqZeroExt.map (Dual.eval 𝕜 P v)
  have he {a b : TrivSqZeroExt 𝕜 (Dual 𝕜 P)} (h : ∀ v, e v a = e v b) : a = b :=
    TrivSqZeroExt.ext (by simpa [e] using congrArg TrivSqZeroExt.fst (h 0))
      (LinearMap.ext fun v ↦ by simpa [e] using congrArg TrivSqZeroExt.snd (h v))
  -- `s (φ w) + D (s ∘ φ) (w)` specialises to the first-order expansions of `s`.
  let j (g : P → 𝕜) : TrivSqZeroExt 𝕜 (Dual 𝕜 P) := inl (g w) + inr (fderiv 𝕜 g w : P →ₗ[𝕜] 𝕜)
  have hj (g : P → 𝕜) (v : P) : e v (j g) = jetDualNumber g w v := by
    ext <;> simp [e, j]
  have hconst {g : P → 𝕜} {a : 𝕜} (h : g =ᶠ[𝓝 w] fun _ ↦ a) : j g = inl a := he fun v ↦ by
    rw [hj, h.jetDualNumber_eq, jetDualNumber_const]
    simp [e]
  let ρ : Γ(X, U) →+* TrivSqZeroExt 𝕜 (Dual 𝕜 P) :=
    { toFun s := j fun z ↦ (φ z).val.sectionValue s
      map_one' := (hconst (by
        filter_upwards [hφ.eventually_mem hw] with z hz
        exact Scheme.Hom.sectionValue_one _
          (Scheme.preimage_eq_top_of_closedPoint_mem _ hz))).trans (inl_one _)
      map_mul' s t := he fun v ↦ by
        simp only [map_mul, hj, Scheme.Hom.sectionValue_mul]
        exact jetDualNumber_mul (hd s) (hd t) v
      map_zero' := (hconst (g := fun z ↦ (φ z).val.sectionValue (0 : Γ(X, U)))
        (.of_forall fun _ ↦ Scheme.Hom.sectionValue_zero _)).trans (inl_zero _)
      map_add' s t := he fun v ↦ by
        simp only [map_add, hj, Scheme.Hom.sectionValue_add]
        exact jetDualNumber_add (hd s) (hd t) v }
  have hle : U ≤ f ⁻¹ᵁ ⊤ := by simp
  obtain ⟨x, hxU, hx⟩ := Points.exists_sectionValue_eq hU hle ρ fun t ↦ (hconst (by
    filter_upwards [hφ.eventually_mem hw] with z hz
    exact Points.sectionValue_appLE _ hle (Scheme.preimage_eq_top_of_closedPoint_mem _ hz)
      t)).trans (algebraMap_eq_inl' k 𝕜 _ _).symm
  refine ⟨x, fun v ↦ (hφ.isJet_iff_of_isAffineOpen hU hw).2 fun s ↦ ?_⟩
  rw [sectionValue_mapAlgHom _ _ hxU, hx]
  exact hj (fun z ↦ (φ z).val.sectionValue s) v

/-- **The tangent map at a fixed point.** Let `φ` be a family analytic at `w` and `c, u : X ⟶ Y`
morphisms over `k` such that `c ∘ φ` is an analytic immersion at `w`. Let `K : P → P` fix `w`, have
derivative `K'` at `w` and satisfy `u (φ z) = c (φ (K z))` for `z` near `w`. Then there is a point
`x` over `φ w` with values in `𝕜 ⊕ P*` whose images `x_v` under evaluation at `v ∈ P` satisfy: the
map `v ↦ c (x_v)` is injective, and `u (x_v) = c (x_{K' v})`. -/
theorem exists_forall_map_mapAlgHom_eq {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of k)}
    {c u : X ⟶ Y} (hc : c ≫ fY = f) (hu : u ≫ fY = f) {K : P → P} {K' : P →L[𝕜] P}
    (hφ : IsAnalyticFamilyAt φ w) (himm : IsAnalyticImmersionAt (fun z ↦ map c hc (φ z)) w)
    (hK : HasFDerivAt K K' w) (hKw : K w = w)
    (h : ∀ᶠ z in 𝓝 w, map u hu (φ z) = map c hc (φ (K z))) :
    ∃ x : Points (R := TrivSqZeroExt 𝕜 (Dual 𝕜 P)) f, mapAlgHom (fstHom k 𝕜 _) x = φ w ∧
      (Function.Injective fun v ↦
        map c hc (mapAlgHom ((TrivSqZeroExt.map (Dual.eval 𝕜 P v)).restrictScalars k) x)) ∧
      ∀ v, map u hu (mapAlgHom ((TrivSqZeroExt.map (Dual.eval 𝕜 P v)).restrictScalars k) x) =
        map c hc (mapAlgHom ((TrivSqZeroExt.map (Dual.eval 𝕜 P (K' v))).restrictScalars k) x) := by
  obtain ⟨x, hx⟩ := hφ.exists_forall_isJet
  refine ⟨x, ?_, fun v v' hv ↦ ?_, fun v ↦ ?_⟩
  · rw [← (hx 0).mapAlgHom_fstHom, mapAlgHom_mapAlgHom]
    congr 1
    ext a <;> simp
  · dsimp only at hv
    exact himm.eq_of_isJet ((hx v).map c hc) (hv ▸ (hx v').map c hc)
  · -- both sides are the jet of `z ↦ c (φ (K z))` at `w` in the direction `v`
    have h' : (fun z ↦ map u hu (φ z)) =ᶠ[𝓝 w] fun z ↦ map c hc (φ (K z)) := h
    have h₁ := (h'.isJet_iff (v := v)).1 ((hx v).map u hu)
    have h₂ : IsAnalyticFamilyAt (fun z ↦ map c hc (φ z)) (K w) := by
      rw [hKw]
      exact himm.isAnalyticFamilyAt
    exact h₁.unique ((isJet_comp_iff h₂ hK).2 (by rw [hKw]; exact (hx (K' v)).map c hc))

end TauCeti.SchemePointTopology
