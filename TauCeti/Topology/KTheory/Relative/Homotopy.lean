/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.KTheory.Relative.Pullback

import TauCeti.Topology.Homotopy.RelativeCylinder

/-!
# Homotopy invariance of the relative topological `K⁰` group

Let `X` be a paracompact R₁ space, for instance a compact Hausdorff space, and let the scalars be a
complete nontrivially normed field that is a normed `ℝ`-algebra, such as `ℝ` or `ℂ`. Two maps of
pairs `(X, Y) → (X', Y')` that are homotopic through maps of pairs induce the same homomorphism
`K(X', Y') → K(X, Y)` (`TauCeti.RelativeTopologicalKZero.pullback_eq_of_homotopicWith`).

The proof compares the two ends of the cylinder. A triple `(E, F, σ)` over
`(X × [0, 1], Y × [0, 1])` is isomorphic to one in which `E` and `F` are pulled back from `X`, by
homotopy invariance of bundles. Then `σ` is a path of isomorphisms over `Y`, which is homotopic to
its value at `0`. Hence `K(X, Y) → K(X × [0, 1], Y × [0, 1])` is surjective
(`TauCeti.RelativeTopologicalKZero.pullback_fst_surjective`), and the restrictions to the two ends,
which are both left inverse to it, agree.

A pair `(X × [0, 1], P)` such that `P` contains `X × {0}` and is preserved by the contractions
`(x, t) ↦ (x, s t)` has trivial relative group
(`TauCeti.RelativeTopologicalKZero.subsingleton_of_mul_mem`), as it is homotopy equivalent to
`(X, X)`.

## Main results

* `TauCeti.RelativeTopologicalKZero.pullback_fst_surjective`: every class on the cylinder of a pair
  is pulled back from the pair.
* `TauCeti.RelativeTopologicalKZero.pullback_eq_of_homotopicWith`: homotopy invariance.
* `TauCeti.RelativeTopologicalKZero.subsingleton_of_mul_mem`: the relative group of a cylinder
  modulo a subset that contains `X × {0}` and is preserved by the contractions `(x, t) ↦ (x, s t)`
  vanishes.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter II, §2.4.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter II, §2.
-/

public section

open CategoryTheory

namespace TauCeti.RelativeTopologicalKZero

open FiniteRankAtlas

universe u u' v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
  {X : Type u} [TopologicalSpace X] [R1Space X] [ParacompactSpace X] {Y : Set X}
  {X' : Type u'} [TopologicalSpace X'] {Y' : Set X'}

/-- Every class on the cylinder `(X × [0, 1], Y × [0, 1])` of a pair is pulled back from the pair
along the projection. -/
theorem pullback_fst_surjective :
    Function.Surjective (pullback 𝕜 (ContinuousMap.fst : C(X × unitInterval, X))
      (Set.mapsTo_preimage _ Y)) := by
  intro z
  obtain ⟨⟨A, D, τ⟩, rfl⟩ := exists_eq_of z
  let i : C(X, X × unitInterval) := cylinderEnd X 0
  have h : (ContinuousMap.id (X × unitInterval)).Homotopic (i.comp .fst) :=
    ⟨⟨⟨fun p ↦ (p.2.1, unitInterval.symm p.1 * p.2.2), by fun_prop⟩,
      fun x ↦ by simp, fun x ↦ by simp [i]⟩⟩
  obtain ⟨a⟩ := A.nonempty_pullback_iso_pullback_of_homotopic h
  obtain ⟨d⟩ := D.nonempty_pullback_iso_pullback_of_homotopic h
  -- Replace `A` and `D` by the pullbacks of their restrictions to `X × {0}`. The pullback along
  -- `i ∘ fst` is literally the iterated pullback (`FiniteRankAtlas.pullback_comp`).
  let S : Set (X × unitInterval) := ContinuousMap.fst ⁻¹' Y
  let R := restrictFunctor 𝕜 (X × unitInterval) S
  let α := (pullbackIdIso A).symm ≪≫ a
  let δ := (pullbackIdIso D).symm ≪≫ d
  let ρ : R.obj ((A.pullback i).pullback .fst) ≅ R.obj ((D.pullback i).pullback .fst) :=
    (R.mapIso α).symm ≪≫ τ ≪≫ R.mapIso δ
  have hρ : of ⟨A, D, τ⟩ = of ⟨(A.pullback i).pullback .fst, (D.pullback i).pullback .fst, ρ⟩ :=
    of_congr (Limits.CategoricalPullback.mkIso α δ
      ((R.mapIso α).hom_inv_id_assoc (τ.hom ≫ (R.mapIso δ).hom)))
  -- The value of `ρ` at the parameter `0` is an isomorphism over `Y`.
  let j : C(Y, S) := ⟨fun y ↦ ⟨(y, 0), y.property⟩, by fun_prop⟩
  let q : C(S, Y) := ⟨fun p ↦ ⟨p.val.1, p.property⟩, by fun_prop⟩
  let ρ₀ : (restrictFunctor 𝕜 X Y).obj (A.pullback i) ≅
      (restrictFunctor 𝕜 X Y).obj (D.pullback i) := (pullbackFunctor 𝕜 j).mapIso ρ
  refine ⟨of ⟨_, _, ρ₀⟩, ?_⟩
  rw [hρ, pullback_of]
  -- The path `s ↦ ρ (y, t s)` joins the pullback of `ρ₀` to `ρ`.
  let m : C(S × unitInterval, S) :=
    ⟨fun p ↦ ⟨(p.1.val.1, p.1.val.2 * p.2), p.1.property⟩, by fun_prop⟩
  let r (y : Y) (t : unitInterval) : (A.pullback i).Fiber y →ₗ[𝕜] (D.pullback i).Fiber y :=
    ρ.hom.fiberMap ⟨(y, t), y.property⟩
  -- The fibres over `(y, t)` do not depend on `t`, so `r` compares the fibre maps over
  -- `(y, t * 0)` and `(y, t * 1)` with those over `(y, 0)` and `(y, t)`.
  refine of_eq_of_finiteRankAtlasHomotopic
    ⟨(pullbackFunctor 𝕜 m).mapIso ρ, fun p ↦ ⟨?_, ?_⟩⟩
  · exact (fiberMap_pullbackMap m ρ.hom (p, 0)).trans <|
      (congrArg (r ⟨p.val.1, p.property⟩) (mul_zero p.val.2)).trans <|
        (fiberMap_pullbackMap j ρ.hom ⟨p.val.1, p.property⟩).symm.trans
          (fiberMap_pullbackMap q ρ₀.hom p).symm
  · exact (fiberMap_pullbackMap m ρ.hom (p, 1)).trans
      (congrArg (r ⟨p.val.1, p.property⟩) (mul_one p.val.2))

/-- **Homotopy invariance.** Two maps of pairs `(X, Y) → (X', Y')` that are homotopic through maps
of pairs induce the same homomorphism `K(X', Y') → K(X, Y)`. -/
theorem pullback_eq_of_homotopicWith {f₀ f₁ : C(X, X')}
    (h : f₀.HomotopicWith f₁ fun f ↦ Set.MapsTo f Y Y') (h₀ : Set.MapsTo f₀ Y Y')
    (h₁ : Set.MapsTo f₁ Y Y') : pullback 𝕜 f₀ h₀ = pullback 𝕜 f₁ h₁ := by
  obtain ⟨H⟩ := h
  have hi (t) : Set.MapsTo (cylinderEnd X t) Y (ContinuousMap.fst ⁻¹' Y) := fun _ hy ↦ hy
  let G : C(X × unitInterval, X') := H.toContinuousMap.comp .prodSwap
  have hG : Set.MapsTo G (ContinuousMap.fst ⁻¹' Y) Y' := fun p hp ↦ H.prop p.2 hp
  -- Both ends of the cylinder induce a left inverse of the surjection
  -- `TauCeti.RelativeTopologicalKZero.pullback_fst_surjective`.
  have key (z : RelativeTopologicalKZero 𝕜 (X × unitInterval) (ContinuousMap.fst ⁻¹' Y)) :
      pullback 𝕜 (cylinderEnd X 0) (hi 0) z = pullback 𝕜 (cylinderEnd X 1) (hi 1) z := by
    obtain ⟨z, rfl⟩ := pullback_fst_surjective z
    -- The composites `fst ∘ cylinderEnd X t` are literally the identity.
    exact (pullback_pullback _ _ (cylinderEnd X 0) (hi 0) z).trans
      (pullback_pullback _ (Set.mapsTo_preimage _ Y) (cylinderEnd X 1) (hi 1) z).symm
  rw [← pullback_congr (ContinuousMap.ext fun x ↦ H.apply_zero x) (f := G.comp (cylinderEnd X 0))
      (hG.comp (hi 0)) h₀,
    ← pullback_congr (ContinuousMap.ext fun x ↦ H.apply_one x) (f := G.comp (cylinderEnd X 1))
      (hG.comp (hi 1)) h₁, pullback_comp G hG _ (hi 0), pullback_comp G hG _ (hi 1)]
  exact AddMonoidHom.ext fun z ↦ key _

/-- If a subset `P` of the cylinder `X × [0, 1]` contains `X × {0}` and is preserved by the
contractions `(x, t) ↦ (x, s t)`, then `K(X × [0, 1], P) = 0`. -/
theorem subsingleton_of_mul_mem {P : Set (X × unitInterval)} (h₀ : ∀ x, (x, 0) ∈ P)
    (hP : ∀ x s t, (x, t) ∈ P → (x, s * t) ∈ P) :
    Subsingleton (RelativeTopologicalKZero 𝕜 (X × unitInterval) P) := by
  let c : C(X × unitInterval, X × unitInterval) := ContinuousMap.fst.prodMk (.const _ 0)
  have hc : Set.MapsTo c Set.univ P := fun p _ ↦ h₀ p.1
  have h : (ContinuousMap.id (X × unitInterval)).HomotopicWith c fun f ↦ Set.MapsTo f P P :=
    ⟨⟨⟨⟨fun p ↦ (p.2.1, unitInterval.symm p.1 * p.2.2), by fun_prop⟩,
      fun p ↦ by simp, fun p ↦ by simp [c]⟩, fun _ p hp ↦ hP p.1 _ p.2 hp⟩⟩
  have hid : AddMonoidHom.id (RelativeTopologicalKZero 𝕜 _ P) = 0 :=
    (pullback_id 𝕜 _ P).symm.trans <|
      (pullback_eq_of_homotopicWith h (Set.mapsTo_id P) (hc.mono_left (Set.subset_univ P))).trans
        (pullback_eq_zero_of_mapsTo_univ c _ hc)
  exact subsingleton_of_forall_eq 0 fun z ↦ DFunLike.congr_fun hid z

end TauCeti.RelativeTopologicalKZero
