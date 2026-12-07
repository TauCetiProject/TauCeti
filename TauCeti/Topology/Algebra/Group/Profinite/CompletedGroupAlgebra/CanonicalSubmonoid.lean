/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CanonicalSubmonoid.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.CosetBasis

/-!
# The canonical submonoid of a completed group algebra

Let `φ : K →* Γ` be a continuous homomorphism of topological groups, typically the inclusion of a
closed subgroup `H` of a profinite group `G`. Through the induced algebra homomorphism
`completedGroupAlgebra.map R φ`, the completed group algebra `R[[Γ]]` is a left module over
`R[[K]]`. The canonical submonoid `TauCeti.completedGroupAlgebra.canonicalSubmonoid R φ` consists of
the `f ∈ R[[Γ]]` for which `R[[Γ]] ⧸ R[[Γ]] f` is finitely generated over `R[[K]]`.

For a compact `p`-adic Lie group `G`, a closed normal subgroup `H` with `G ⧸ H ≅ ℤ_p` and
`R = ℤ_p`, this is the canonical Ore set `S ⊆ Λ(G)` of Coates–Fukaya–Kato–Sujatha–Venjakob,
relative to `Λ(H)`. Since `R[[K]]` is finite free over `R[[H']]` for an open subgroup `H'` of
`K` (`TauCeti.completedGroupAlgebra.finite_of_isOpen`), the set `S` does not change when `H` is
replaced by an open subgroup (`canonicalSubmonoid_comp_subtype_of_isOpen`): `S` may be computed
relative to any open subgroup of finite index of `H`, for instance a pro-`p` one.

## Main definitions

* `TauCeti.completedGroupAlgebra.canonicalSubmonoid R φ hφ`: the canonical submonoid of `R[[Γ]]`
  relative to `R[[K]]`.

## Main results

* `TauCeti.completedGroupAlgebra.mem_canonicalSubmonoid`: the defining finiteness condition.
* `TauCeti.completedGroupAlgebra.canonicalSubmonoid_comp_subtype_of_isOpen`: replacing `K` by an
  open subgroup of finite index does not change the canonical submonoid.
* `TauCeti.completedGroupAlgebra.canonicalSubmonoid_subtype_eq_top_of_isOpen`: relative to an open
  subgroup of finite index of `Γ`, every element is canonical.

## References

* J. Coates, T. Fukaya, K. Kato, R. Sujatha, O. Venjakob, *The `GL₂` main conjecture for elliptic
  curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §2.
-/

public section

namespace TauCeti.completedGroupAlgebra

universe u v w

variable (R : Type u) [CommRing R] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  {K : Type w} [Group K] [TopologicalSpace K]

/-- Left multiplication on `R[[Γ]]` is compatible with the action of `R[[K]]` through `map R φ`:
`(c • x) * y = c • (x * y)`. -/
theorem isScalarTower_map (φ : K →* Γ) (hφ : Continuous φ) :
    letI := (map R φ hφ).toRingHom.toModule
    IsScalarTower (completedGroupAlgebra R K) (completedGroupAlgebra R Γ)
      (completedGroupAlgebra R Γ) :=
  letI := (map R φ hφ).toRingHom.toModule
  ⟨fun _ _ _ ↦ by simp only [RingHom.toModule_smul, smul_eq_mul, mul_assoc]⟩

/-- The **canonical submonoid** of the completed group algebra `R[[Γ]]` relative to a continuous
homomorphism `φ : K →* Γ`: the `f` such that `R[[Γ]] ⧸ R[[Γ]] f` is a finitely generated
`R[[K]]`-module, `R[[K]]` acting through `map R φ`. For the inclusion of a closed normal subgroup
`H` of a compact `p`-adic Lie group `G` with `G ⧸ H ≅ ℤ_p`, this is the canonical Ore set of
`Λ(G)`. -/
noncomputable def canonicalSubmonoid (φ : K →* Γ) (hφ : Continuous φ) :
    Submonoid (completedGroupAlgebra R Γ) :=
  letI := (map R φ hφ).toRingHom.toModule
  haveI := isScalarTower_map R φ hφ
  TauCeti.canonicalSubmonoid (completedGroupAlgebra R K) (completedGroupAlgebra R Γ)

variable {R}

/-- An element `f` is canonical relative to `φ` exactly when `R[[Γ]] ⧸ R[[Γ]] f` is finite over
`R[[K]]`, acting through `map R φ`. -/
theorem mem_canonicalSubmonoid {φ : K →* Γ} {hφ : Continuous φ} {f : completedGroupAlgebra R Γ} :
    letI := (map R φ hφ).toRingHom.toModule
    haveI := isScalarTower_map R φ hφ
    f ∈ canonicalSubmonoid R φ hφ ↔ Module.Finite (completedGroupAlgebra R K)
      (completedGroupAlgebra R Γ ⧸ Submodule.span (completedGroupAlgebra R Γ) {f}) :=
  letI := (map R φ hφ).toRingHom.toModule
  haveI := isScalarTower_map R φ hφ
  TauCeti.mem_canonicalSubmonoid

/-- Units of `R[[Γ]]`, for instance group elements, are canonical. -/
theorem mem_canonicalSubmonoid_of_isUnit {φ : K →* Γ} {hφ : Continuous φ}
    {u : completedGroupAlgebra R Γ} (hu : IsUnit u) : u ∈ canonicalSubmonoid R φ hφ :=
  letI := (map R φ hφ).toRingHom.toModule
  haveI := isScalarTower_map R φ hφ
  TauCeti.mem_canonicalSubmonoid_of_isUnit hu

variable (R)

/-- **Passing to an open subgroup.** For an open subgroup `H` of finite index of `K`, an element
of `R[[Γ]]` is canonical relative to `φ` exactly when it is canonical relative to the restriction
of `φ` to `H`: `R[[K]]` is a finite `R[[H]]`-module. -/
theorem canonicalSubmonoid_comp_subtype_of_isOpen [SeparatelyContinuousMul K] (φ : K →* Γ)
    (hφ : Continuous φ) {H : Subgroup K} (hH : IsOpen (H : Set K)) [H.FiniteIndex] :
    canonicalSubmonoid R (φ.comp H.subtype) (hφ.comp continuous_subtypeVal) =
      canonicalSubmonoid R φ hφ := by
  let _ := (map R φ hφ).toRingHom.toModule
  let _ := (map R H.subtype continuous_subtypeVal).toRingHom.toModule
  let _ := (map R (φ.comp H.subtype) (hφ.comp continuous_subtypeVal)).toRingHom.toModule
  have := isScalarTower_map R φ hφ
  have := isScalarTower_map R (φ.comp H.subtype) (hφ.comp continuous_subtypeVal)
  have : IsScalarTower (completedGroupAlgebra R H) (completedGroupAlgebra R K)
      (completedGroupAlgebra R Γ) := ⟨fun c b a ↦ by
    simp only [RingHom.toModule_smul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
      mul_assoc]
    rw [map_comp R H.subtype continuous_subtypeVal φ hφ, AlgHom.comp_apply]⟩
  have := finite_of_isOpen R hH
  exact TauCeti.canonicalSubmonoid_eq_of_finite (completedGroupAlgebra R H)

/-- Relative to an open subgroup `H` of finite index of `Γ`, every element of `R[[Γ]]` is
canonical: `R[[Γ]]` itself is finite over `R[[H]]`. -/
theorem canonicalSubmonoid_subtype_eq_top_of_isOpen [SeparatelyContinuousMul Γ] {H : Subgroup Γ}
    (hH : IsOpen (H : Set Γ)) [H.FiniteIndex] :
    canonicalSubmonoid R H.subtype continuous_subtypeVal = ⊤ :=
  let _ := (map R H.subtype continuous_subtypeVal).toRingHom.toModule
  have := isScalarTower_map R H.subtype continuous_subtypeVal
  TauCeti.canonicalSubmonoid_eq_top_iff.mpr (finite_of_isOpen R hH)

end TauCeti.completedGroupAlgebra
