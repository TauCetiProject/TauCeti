/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RepresentationTheory.Basic

/-!
# Orbit and joint continuity of finite-dimensional representations from linear functionals

For a finite-dimensional representation `ρ` of a topological monoid `G` on a vector space `V` over
a topological field `F`, continuity of all scalar linear functionals `g ↦ l (ρ g v)` (or more
generally all `F`-linear maps `V →ₗ[F] E` into a space `E` receiving a topological embedding
`ι : F →ₗ[F] E`, such as `ℚ_p ↪ ℚ̄_p`) implies continuity of every orbit map `g ↦ ρ g v`.

Over a complete nontrivially normed field `F` with Hausdorff `V`, weak continuity is equivalent to
orbit continuity and further equivalent to joint continuity of the action `(g, v) ↦ ρ g v`.
Transporting along a submonoid restriction `D ≤ G` and the inverse of an inducing isomorphism
`e : D ≃* H` transfers joint continuity to `H` (for instance, from a Galois group to a
decomposition group and across an open-embedding identification `D_A ≃* G_F`).

## Main results

* `Representation.continuous_orbit_of_forall_linearMap`: weak continuity implies orbit continuity
  for any finite-dimensional `V` with continuous addition and scalar multiplication.
* `Representation.continuous_orbit_of_forall_linearMap_of_isInducing`: the same when linear maps
  are tested with values in an `F`-module `E` via a topological embedding `ι : F →ₗ[F] E`.
* `Representation.continuous_orbit_iff_forall_linearMap`: equivalence of orbit continuity and weak
  continuity over a complete nontrivially normed field.
* `Representation.continuous_uncurry_of_forall_linearMap`,
  `Representation.continuous_uncurry_iff_forall_linearMap`: equivalence of joint continuity of
  `(g, v) ↦ ρ g v` and weak continuity over a complete nontrivially normed field.
* `Representation.continuous_uncurry_comp_symm_of_isInducing`: transport of joint continuity along
  a submonoid `D ≤ G` and an inducing isomorphism `e : D ≃* H`.
-/

public section

namespace Representation

section WeakToOrbit

variable {F G V : Type*} [Field F] [TopologicalSpace F] [Monoid G] [TopologicalSpace G]
  [AddCommGroup V] [Module F V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul F V]
  [FiniteDimensional F V]

/-- On a finite-dimensional vector space with continuous addition and scalar multiplication,
continuity of `g ↦ l (ρ g v)` for every linear functional `l : V →ₗ[F] F` implies continuity of
the orbit map `g ↦ ρ g v`. -/
theorem continuous_orbit_of_forall_linearMap (ρ : Representation F G V) (v : V)
    (h : ∀ l : V →ₗ[F] F, Continuous fun g : G ↦ l (ρ g v)) :
    Continuous fun g : G ↦ ρ g v := by
  let b := Module.finBasis F V
  have hsum : (fun g : G ↦ ρ g v) = fun g : G ↦ ∑ i, b.coord i (ρ g v) • b i :=
    funext fun g ↦ (b.sum_equivFun (ρ g v)).symm
  rw [hsum]
  have hcoord : ∀ i, Continuous fun g : G ↦ b.coord i (ρ g v) := fun i ↦ h (b.coord i)
  fun_prop

/-- If `ι : F →ₗ[F] E` is a topological embedding (`Topology.IsInducing ι`) and `g ↦ l (ρ g v)` is
continuous for every `F`-linear map `l : V →ₗ[F] E`, then the orbit map `g ↦ ρ g v` is
continuous. -/
theorem continuous_orbit_of_forall_linearMap_of_isInducing {E : Type*} [AddCommGroup E]
    [Module F E] [TopologicalSpace E] (ι : F →ₗ[F] E) (hι : Topology.IsInducing ι)
    (ρ : Representation F G V) (v : V)
    (h : ∀ l : V →ₗ[F] E, Continuous fun g : G ↦ l (ρ g v)) :
    Continuous fun g : G ↦ ρ g v :=
  continuous_orbit_of_forall_linearMap ρ v fun l ↦
    hι.continuous_iff.mpr (h (ι.comp l))

end WeakToOrbit

section CompleteNormed

variable {F G V : Type*} [NontriviallyNormedField F] [CompleteSpace F] [Monoid G]
  [TopologicalSpace G] [AddCommGroup V] [Module F V] [TopologicalSpace V] [T2Space V]
  [IsTopologicalAddGroup V] [ContinuousSMul F V] [FiniteDimensional F V]

/-- Over a complete nontrivially normed field, a finite-dimensional representation has continuous
orbit `g ↦ ρ g v` if and only if `g ↦ l (ρ g v)` is continuous for every linear functional
`l : V →ₗ[F] F`. -/
theorem continuous_orbit_iff_forall_linearMap (ρ : Representation F G V) (v : V) :
    Continuous (fun g : G ↦ ρ g v) ↔ ∀ l : V →ₗ[F] F, Continuous fun g : G ↦ l (ρ g v) :=
  ⟨fun h l ↦ (LinearMap.continuous_of_finiteDimensional l).comp h,
    continuous_orbit_of_forall_linearMap ρ v⟩

/-- Over a complete nontrivially normed field, weak continuity of a finite-dimensional
representation implies joint continuity of `(g, v) ↦ ρ g v`. -/
theorem continuous_uncurry_of_forall_linearMap (ρ : Representation F G V)
    (h : ∀ (v : V) (l : V →ₗ[F] F), Continuous fun g : G ↦ l (ρ g v)) :
    Continuous fun p : G × V ↦ ρ p.fst p.snd := by
  let b := Module.finBasis F V
  have hsum : (fun p : G × V ↦ ρ p.fst p.snd) =
      fun p : G × V ↦ ∑ i, b.coord i p.snd • ρ p.fst (b i) :=
    funext fun p ↦ by
      conv_lhs => rw [← b.sum_equivFun p.snd]
      simp only [map_sum, map_smul, Module.Basis.equivFun_apply, Module.Basis.coord_apply]
  rw [hsum]
  have hterm : ∀ i, Continuous fun p : G × V ↦ b.coord i p.snd • ρ p.fst (b i) := fun i ↦
    ((LinearMap.continuous_of_finiteDimensional (b.coord i)).comp continuous_snd).smul
      ((continuous_orbit_of_forall_linearMap ρ (b i) (h (b i))).comp continuous_fst)
  fun_prop

/-- Over a complete nontrivially normed field, a finite-dimensional representation has jointly
continuous action `G × V → V` if and only if `g ↦ l (ρ g v)` is continuous for every `v : V` and
every linear functional `l : V →ₗ[F] F`. -/
theorem continuous_uncurry_iff_forall_linearMap (ρ : Representation F G V) :
    Continuous (fun p : G × V ↦ ρ p.fst p.snd) ↔
      ∀ (v : V) (l : V →ₗ[F] F), Continuous fun g : G ↦ l (ρ g v) :=
  ⟨fun h _ l ↦
    (LinearMap.continuous_of_finiteDimensional l).comp
      (h.comp (continuous_id.prodMk continuous_const)),
    continuous_uncurry_of_forall_linearMap ρ⟩

/-- If `ρ` is weakly continuous on `G`, `D ≤ G` is a submonoid, and `e : D ≃* H` is a topological
embedding (`Topology.IsInducing e`), then the transported representation
`(ρ.comp D.subtype).comp e.symm.toMonoidHom` on `H` has jointly continuous action `H × V → V`. -/
theorem continuous_uncurry_comp_symm_of_isInducing {H : Type*} [Monoid H] [TopologicalSpace H]
    (ρ : Representation F G V) (D : Submonoid G) (e : D ≃* H) (he : Topology.IsInducing e)
    (h : ∀ (v : V) (l : V →ₗ[F] F), Continuous fun g : G ↦ l (ρ g v)) :
    Continuous fun p : H × V ↦ ((ρ.comp D.subtype).comp e.symm.toMonoidHom) p.fst p.snd := by
  have hsymm : Continuous e.symm :=
    (he.continuous_iff (f := e.symm)).mpr (by simpa [Function.comp_def] using continuous_id')
  exact (continuous_uncurry_of_forall_linearMap ρ h).comp
    ((continuous_subtypeVal.comp hsymm).prodMap continuous_id)

end CompleteNormed

end Representation
