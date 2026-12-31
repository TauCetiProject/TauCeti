/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient.Torsion
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Immersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Module.DiscreteSubgroup
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
import TauCeti.Topology.Algebra.PointTopology.Scheme.Separation
import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup

/-!
# Uniformisations of a group scheme

Let `A` be a group scheme over `Spec k`, let `R` be a `k`-algebra together with a homomorphism of
`k`-algebras `ψ : R → ℂ` (the instances `[Algebra R ℂ] [IsScalarTower k R ℂ]`), and let `V` be a
complex normed space. A homomorphism `e : V → A(R)` to the group of `R`-points of `A` is a
*uniformisation* of `A` by `V` (`TauCeti.SchemePointTopology.IsUniformization`) if

* it is surjective;
* its kernel is a full lattice in `V`: a discrete subgroup that spans `V` over `ℝ`;
* the family `V → A(ℂ)` obtained by composing `e` with the map `A(R) → A(ℂ)` induced by `ψ` is a
  holomorphic immersion at every point of `V`;
* every homomorphism `ℂⁿ → A(R)` whose composite with `A(R) → A(ℂ)` is holomorphic at `0` factors
  through `e` by a `ℂ`-linear map `ℂⁿ → V`.

The cases of interest are `R = k` a valuation ring with fraction field `ℂ`, where `e` takes values
in the points of `A` over the base, and `R = ℂ`, where `e` takes values in the complex points of
`A`, that is in the complex points of a fibre of `A`.

The linear factor in the last condition is unique, and the condition holds for homomorphisms from
every complex normed space, not only from `ℂⁿ`. Hence two uniformisations of the same `A(R)`,
for the same `A`, `R` and map `ψ`, differ by a `ℂ`-linear isomorphism, so that the complex
dimension of `V` is determined by `A`, `R` and `ψ`;
conversely a uniformisation composed with a continuous linear isomorphism is one. A uniformised
group is commutative, being a quotient of `V`; for a commutative group scheme `A` and a
finite-dimensional `V`, the group `A(R)` has exactly `|m| ^ (2 * dim V)` points killed by a
nonzero integer `m`.

## Main definitions

* `TauCeti.SchemePointTopology.IsUniformization`: a homomorphism from a complex normed space to
  the group of points of a group scheme is a uniformisation.

## Main results

* `TauCeti.SchemePointTopology.IsUniformization.isAnalyticFamilyAt_toMul`,
  `TauCeti.SchemePointTopology.IsUniformization.toMul_add_of_mem`: a uniformisation of the complex
  points is holomorphic at every point, and the family of points is periodic under the kernel.
* `TauCeti.SchemePointTopology.isUniformization_iff`,
  `TauCeti.SchemePointTopology.isUniformization_complex_iff`: the definition, unfolded, and its
  form for the complex points, where the family of complex points under `e` is `e` itself.
* `TauCeti.SchemePointTopology.IsUniformization.exists_linearMap`,
  `TauCeti.SchemePointTopology.IsUniformization.linearMap_ext`,
  `TauCeti.SchemePointTopology.IsUniformization.existsUnique_linearMap`: a homomorphism `γ` from a
  complex normed space to `A(R)`, whose composite with `A(R) → A(ℂ)` is holomorphic at `0`,
  factors through a uniformisation by a `ℂ`-linear map, which is unique. The uniqueness holds for
  every additive homomorphism with discrete kernel
  (`AddMonoidHom.linearMap_ext_of_discreteTopology_ker`).
* `TauCeti.SchemePointTopology.IsUniformization.exists_linearEquiv`,
  `TauCeti.SchemePointTopology.IsUniformization.finrank_eq`,
  `TauCeti.SchemePointTopology.IsUniformization.comp_continuousLinearEquiv`: two uniformisations
  `e : V → A(R)` and `e' : V' → A(R)` of the same `A(R)`, with the same map `A(R) → A(ℂ)`, differ
  by a `ℂ`-linear isomorphism `V' ≃ V`, so `V` and `V'` have the same complex `finrank`; a
  uniformisation composed with a continuous linear isomorphism is a uniformisation.
* `TauCeti.SchemePointTopology.IsUniformization.linearLift`: a homomorphism `g : A ⟶ B` of
  uniformised group schemes lifts to a unique `ℂ`-linear map between the uniformising spaces
  (`apply_linearLift`, `eq_linearLift`). It is functorial in `g` (`linearLift_id`,
  `linearLift_comp`) and maps the kernel of the first uniformisation into that of the second
  (`linearLift_mem_ker`), with index the order of the kernel of `g` on points
  (`relIndex_ker_linearLift`), so it restricts to a map of kernels
  (`TauCeti.SchemePointTopology.IsUniformization.latticeMap`, with `latticeMap_id` and
  `latticeMap_comp`). Both are additive in `g` (`linearLift_mul`, `latticeMap_mul`), the inversion
  of a commutative `A` gives `-1` (`linearLift_inv`, `latticeMap_inv`), and the map of kernels
  determines the action of `g` on points (`latticeMap_eq_iff`).
* `TauCeti.SchemePointTopology.IsUniformization.quotientKerEquiv`: for a uniformisation `e` of
  the complex points by a finite-dimensional `V`, the induced isomorphism of topological groups
  `V / ker e ≃ A(ℂ)`.
* `TauCeti.SchemePointTopology.IsUniformization.isMulCommutative_points`: a uniformised group of
  points is commutative.
* `TauCeti.SchemePointTopology.IsUniformization.isOpenQuotientMap`: a uniformisation of the complex
  points by a finite-dimensional space is an open quotient map.
* `TauCeti.SchemePointTopology.IsUniformization.isZLattice_toIntSubmodule_ker`,
  `TauCeti.SchemePointTopology.IsUniformization.isZLattice`: the kernel of a uniformisation is a
  full lattice, in the form of `IsZLattice`; for finite-dimensional `V` it is free
  (`free_toIntSubmodule_ker`) and finitely generated (`finite_toIntSubmodule_ker`).
* `TauCeti.SchemePointTopology.IsUniformization.natCard_torsionBy`: for a commutative group scheme
  `A` uniformised by a finite-dimensional `V`, the `Nat.card` of the points of `A(R)` killed by an
  integer `m` is `|m| ^ (2 * dim V)`; for `m ≠ 0` this is their number, and for `m = 0` it says
  that `A(R)` is infinite unless `V = 0`.

## References

* D. Mumford, *Abelian Varieties*, §§1–2, for the uniformisation of a complex abelian variety by
  the exponential map of its tangent space at `0`.
* Compare `New.Uniformisation` and `New.Uniformisation.card_torsion`
  (`Lib/Shimura/Uniformisation/HolomorphicFamilies`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for uniformisations of commutative group schemes.
-/

public section

open CategoryTheory AlgebraicGeometry Module MonObj

namespace TauCeti.SchemePointTopology

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Algebra k ℂ] [Algebra R ℂ]
  [IsScalarTower k R ℂ] {A : Over (Spec (.of k))} [GrpObj A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A homomorphism `e` from a complex normed space `V` to the group of `R`-points of a group
scheme `A` over `Spec k`, for a `k`-algebra `R` with the homomorphism of `k`-algebras
`ψ = IsScalarTower.toAlgHom k R ℂ : R → ℂ`, is a **uniformisation** of `A` by `V` if it is
surjective, its kernel is a full lattice in `V`, the family `V → A(ℂ)` obtained by applying the
map `mapAlgHom ψ : A(R) → A(ℂ)` after `e` is a holomorphic immersion at every point, and every
homomorphism `ℂⁿ → A(R)` whose composite with `mapAlgHom ψ` is holomorphic at `0` factors through
`e` by a `ℂ`-linear map. See `TauCeti.SchemePointTopology.IsUniformization.exists_linearMap` for
the last property on every complex normed space. -/
structure IsUniformization (e : V →+ Additive (Points (R := R) A.hom)) : Prop where
  /-- A uniformisation is surjective. -/
  surjective : Function.Surjective e
  /-- The kernel of a uniformisation is discrete. -/
  discreteTopology_ker : DiscreteTopology e.ker
  /-- The kernel of a uniformisation spans the space over `ℝ`. -/
  span_ker_eq_top : Submodule.span ℝ (e.ker : Set V) = ⊤
  /-- The family of complex points under a uniformisation is a holomorphic immersion at every
  point. -/
  isAnalyticImmersionAt (z : V) :
    IsAnalyticImmersionAt (fun z ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (e z).toMul) z
  /-- A homomorphism from `ℂⁿ` whose family of complex points is holomorphic at `0` factors
  through a uniformisation by a `ℂ`-linear map. -/
  exists_linearMap_pi (n : ℕ) (γ : (Fin n → ℂ) →+ Additive (Points (R := R) A.hom)) :
    IsAnalyticFamilyAt (fun w ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (γ w).toMul) 0 →
      ∃ F : (Fin n → ℂ) →ₗ[ℂ] V, ∀ w, γ w = e (F w)

/-- The definition of a uniformisation, unfolded: `e` is surjective, its kernel is discrete and
spans `V` over `ℝ`, the family of complex points under `e` is a holomorphic immersion at every
point, and every homomorphism from `ℂⁿ` whose family of complex points is holomorphic at `0`
factors through `e` by a `ℂ`-linear map. -/
theorem isUniformization_iff {e : V →+ Additive (Points (R := R) A.hom)} :
    IsUniformization e ↔ Function.Surjective e ∧ DiscreteTopology e.ker ∧
      Submodule.span ℝ (e.ker : Set V) = ⊤ ∧
      (∀ z, IsAnalyticImmersionAt
        (fun z ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (e z).toMul) z) ∧
      ∀ (n : ℕ) (γ : (Fin n → ℂ) →+ Additive (Points (R := R) A.hom)),
        IsAnalyticFamilyAt (fun w ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (γ w).toMul) 0 →
          ∃ F : (Fin n → ℂ) →ₗ[ℂ] V, ∀ w, γ w = e (F w) :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- **Uniformisations of the complex points.** A homomorphism `e` from `V` to the group of complex
points of `A` is a uniformisation if and only if it is surjective, its kernel is a full lattice, it
is a holomorphic immersion at every point, and every homomorphism `ℂⁿ → A(ℂ)` holomorphic at `0`
factors through `e` by a `ℂ`-linear map. -/
theorem isUniformization_complex_iff {e : V →+ Additive (Points (R := ℂ) A.hom)} :
    IsUniformization e ↔ Function.Surjective e ∧ DiscreteTopology e.ker ∧
      Submodule.span ℝ (e.ker : Set V) = ⊤ ∧
      (∀ z, IsAnalyticImmersionAt (fun z ↦ (e z).toMul) z) ∧
      ∀ (n : ℕ) (γ : (Fin n → ℂ) →+ Additive (Points (R := ℂ) A.hom)),
        IsAnalyticFamilyAt (fun w ↦ (γ w).toMul) 0 →
          ∃ F : (Fin n → ℂ) →ₗ[ℂ] V, ∀ w, γ w = e (F w) := by
  simp only [isUniformization_iff, TauCeti.IsScalarTower.toAlgHom_self, mapAlgHom_id]

namespace IsUniformization

variable {e : V →+ Additive (Points (R := R) A.hom)}

/-- The family of complex points under a uniformisation is holomorphic at every point. -/
theorem isAnalyticFamilyAt (h : IsUniformization e) (z : V) :
    IsAnalyticFamilyAt (fun z ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (e z).toMul) z :=
  (h.isAnalyticImmersionAt z).isAnalyticFamilyAt

/-- A uniformisation of the complex points is a family of complex points that is a holomorphic
immersion at every point. -/
theorem isAnalyticImmersionAt_toMul {e : V →+ Additive (Points (R := ℂ) A.hom)}
    (h : IsUniformization e) (z : V) : IsAnalyticImmersionAt (fun z ↦ (e z).toMul) z := by
  obtain ⟨-, -, -, himm, -⟩ := isUniformization_complex_iff.1 h
  exact himm z

/-- A uniformisation of the complex points is a family of complex points holomorphic at every
point. -/
theorem isAnalyticFamilyAt_toMul {e : V →+ Additive (Points (R := ℂ) A.hom)}
    (h : IsUniformization e) (z : V) : IsAnalyticFamilyAt (fun z ↦ (e z).toMul) z :=
  (h.isAnalyticImmersionAt_toMul z).isAnalyticFamilyAt

omit [Algebra k ℂ] [Algebra R ℂ] [IsScalarTower k R ℂ] [NormedSpace ℂ V] in
/-- The family of points under a homomorphism `e`, for instance a uniformisation, is periodic under
the kernel of `e`. -/
theorem toMul_add_of_mem {L : Submodule ℤ V} (hL : e.ker = L.toAddSubgroup) {l : V} (hl : l ∈ L)
    (z : V) : (e (z + l)).toMul = (e z).toMul := by
  have h : e l = 0 := by rwa [← AddMonoidHom.mem_ker, hL, Submodule.mem_toAddSubgroup]
  rw [map_add, h, add_zero]

/-- A uniformised group of points is commutative, being a quotient of a vector space. -/
theorem isMulCommutative_points (h : IsUniformization e) :
    IsMulCommutative (Points (R := R) A.hom) :=
  Function.Surjective.isMulCommutative (M := Multiplicative V)
    (f := AddMonoidHom.toMultiplicativeLeft e) fun x ↦ h.surjective (.ofMul x)

/-- A `ℤ`-submodule that is the kernel of a uniformisation is discrete. -/
theorem discreteTopology (h : IsUniformization e) {L : Submodule ℤ V}
    (hL : e.ker = L.toAddSubgroup) : DiscreteTopology L := by
  have h' := h.discreteTopology_ker
  rw [hL] at h'
  exact inferInstanceAs (DiscreteTopology L.toAddSubgroup)

/-- A discrete `ℤ`-submodule that is the kernel of a uniformisation is a full lattice. -/
theorem isZLattice (h : IsUniformization e) {L : Submodule ℤ V} [DiscreteTopology L]
    (hL : e.ker = L.toAddSubgroup) : IsZLattice ℝ L :=
  ⟨by rw [← h.span_ker_eq_top, hL, Submodule.coe_toAddSubgroup]⟩

/-- The kernel of a uniformisation, as a `ℤ`-submodule, is a full lattice; its discreteness is the
instance `AddSubgroup.discreteTopology_toIntSubmodule` applied to `h.discreteTopology_ker`. -/
theorem isZLattice_toIntSubmodule_ker (h : IsUniformization e) :
    haveI := h.discreteTopology_ker
    IsZLattice ℝ e.ker.toIntSubmodule :=
  have := h.discreteTopology_ker
  h.isZLattice (AddSubgroup.toIntSubmodule_toAddSubgroup e.ker).symm

/-- The kernel of a uniformisation is a free abelian group. -/
theorem free_toIntSubmodule_ker [FiniteDimensional ℂ V] (h : IsUniformization e) :
    Module.Free ℤ e.ker.toIntSubmodule :=
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  ZLattice.module_free ℝ _

/-- The kernel of a uniformisation is a finitely generated abelian group. -/
theorem finite_toIntSubmodule_ker [FiniteDimensional ℂ V] (h : IsUniformization e) :
    Module.Finite ℤ e.ker.toIntSubmodule :=
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  ZLattice.module_finite ℝ _

/-- **The linear factor through a uniformisation is unique.** Two `ℂ`-linear maps to `V` that
agree after a uniformisation by `V` are equal. -/
theorem linearMap_ext (h : IsUniformization e) {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {F G : W →ₗ[ℂ] V} (hFG : ∀ w, e (F w) = e (G w)) : F = G :=
  -- The kernel is discrete.
  have := h.discreteTopology_ker
  e.linearMap_ext_of_discreteTopology_ker hFG

/-- **The universal property of a uniformisation.** A homomorphism `γ` from a complex normed space
`W` to `A(R)`, whose composite with `A(R) → A(ℂ)` is holomorphic at `0`, factors through a
uniformisation by a `ℂ`-linear map. -/
theorem exists_linearMap (h : IsUniformization e) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (γ : W →+ Additive (Points (R := R) A.hom))
    (hγ : IsAnalyticFamilyAt (fun w ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (γ w).toMul) 0) :
    ∃ F : W →ₗ[ℂ] V, ∀ w, γ w = e (F w) := by
  classical
  -- A linear factor `F s` on the span of each finite set `s`, which is a copy of some `ℂⁿ`.
  have hS (s : Finset W) : ∃ F : Submodule.span ℂ (s : Set W) →ₗ[ℂ] V,
      ∀ w : Submodule.span ℂ (s : Set W), γ w = e (F w) := by
    let c := (finBasis ℂ (Submodule.span ℂ (s : Set W))).equivFunL
    let i := (Submodule.span ℂ (s : Set W)).subtypeL ∘L c.symm.toContinuousLinearMap
    have hγ' : IsAnalyticFamilyAt
        (fun w ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (γ w).toMul) (i 0) := by
      rwa [map_zero]
    obtain ⟨F, hF⟩ := h.exists_linearMap_pi _ (γ.comp i.toLinearMap.toAddMonoidHom)
      (hγ'.comp_analyticAt (i.analyticAt 0))
    exact ⟨F ∘ₗ c, fun w ↦ by simpa [i] using hF (c w)⟩
  choose F hF using hS
  -- The factors are unique, so they are compatible with the inclusions of spans; glue them.
  let K (s : Finset W) : Submodule ℂ W := Submodule.span ℂ (s : Set W)
  have hK : Monotone K := fun s t hst ↦ Submodule.span_mono (Finset.coe_subset.2 hst)
  have hFK (s t : Finset W) (hst : K s ≤ K t) : F s = F t ∘ₗ Submodule.inclusion hst :=
    h.linearMap_ext fun w ↦ (hF s w).symm.trans (hF t (Submodule.inclusion hst w))
  have hmem (w : W) : w ∈ K {w} := Submodule.subset_span (Finset.mem_singleton_self w)
  have hT : (⊤ : Submodule ℂ W) ≤ ⨆ s, K s := fun w _ ↦ Submodule.mem_iSup_of_mem {w} (hmem w)
  refine ⟨Submodule.iSupLift K hK.directed_le F hFK ⊤ hT ∘ₗ
    Submodule.topEquiv.symm.toLinearMap, fun w ↦ ?_⟩
  rw [LinearMap.comp_apply, Submodule.iSupLift_of_mem _ (hmem w)]
  exact hF {w} ⟨w, hmem w⟩

/-- A homomorphism from a complex normed space to `A(R)`, whose composite with `A(R) → A(ℂ)` is
holomorphic at `0`, factors through a uniformisation by a unique `ℂ`-linear map. -/
theorem existsUnique_linearMap (h : IsUniformization e) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (γ : W →+ Additive (Points (R := R) A.hom))
    (hγ : IsAnalyticFamilyAt (fun w ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (γ w).toMul) 0) :
    ∃! F : W →ₗ[ℂ] V, ∀ w, γ w = e (F w) :=
  let ⟨F, hF⟩ := h.exists_linearMap γ hγ
  ⟨F, hF, fun G hG ↦ h.linearMap_ext fun w ↦ by rw [← hF, ← hG]⟩

/-- A uniformisation composed with a continuous linear isomorphism of the uniformising space is
a uniformisation. -/
theorem comp_continuousLinearEquiv {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    (h : IsUniformization e) (F : V' ≃L[ℂ] V) :
    IsUniformization (e.comp F.toLinearEquiv.toAddMonoidHom) where
  surjective := h.surjective.comp F.surjective
  discreteTopology_ker := by
    have := h.discreteTopology_ker
    -- The kernel of the composite is the preimage of the kernel of `e` under `F`.
    rw [← SetLike.isDiscrete_iff_discreteTopology, ← AddMonoidHom.comap_ker,
      AddSubgroup.coe_comap, isDiscrete_iff_discreteTopology]
    exact DiscreteTopology.preimage_of_continuous_injective (e.ker : Set V) F.continuous
      F.injective
  span_ker_eq_top := by
    -- The kernel of the composite is the preimage of the kernel of `e` under `F`, which is onto,
    -- so its span is the preimage of the span of the kernel of `e`, which is everything.
    rw [← AddMonoidHom.comap_ker, AddSubgroup.coe_comap]
    have hpre := Submodule.span_preimage_eq (R := ℝ)
      (f := (F : V' →L[ℂ] V).toLinearMap.restrictScalars ℝ) ⟨0, e.ker.zero_mem⟩
      fun x _ ↦ ⟨F.symm x, F.apply_symm_apply x⟩
    rw [h.span_ker_eq_top, Submodule.comap_top] at hpre
    -- `F` restricted to `ℝ` and `F.toLinearEquiv.toAddMonoidHom` have the same coercion `⇑F`.
    exact hpre
  isAnalyticImmersionAt z :=
    (h.isAnalyticImmersionAt (F z)).comp (F.analyticAt z) (by rw [F.fderiv]; exact F.injective)
  exists_linearMap_pi n γ hγ := by
    obtain ⟨G, hG⟩ := h.exists_linearMap_pi n γ hγ
    exact ⟨F.symm.toLinearMap ∘ₗ G, fun w ↦ by simp [hG]⟩

section Comparison

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {e' : V' →+ Additive (Points (R := R) A.hom)}

/-- **Two uniformisations of the same group differ by a linear isomorphism.** If `e : V → A(R)`
and `e' : V' → A(R)` are uniformisations of the same `A(R)`, for the same map `A(R) → A(ℂ)`
induced by `ψ`, then `e' = e ∘ F` for a `ℂ`-linear isomorphism `F : V' ≃ V`. -/
theorem exists_linearEquiv (h : IsUniformization e) (h' : IsUniformization e') :
    ∃ F : V' ≃ₗ[ℂ] V, ∀ z, e' z = e (F z) := by
  obtain ⟨F, hF⟩ := h.exists_linearMap e' (h'.isAnalyticFamilyAt 0)
  obtain ⟨G, hG⟩ := h'.exists_linearMap e (h.isAnalyticFamilyAt 0)
  refine ⟨.ofLinearMap F G (h.linearMap_ext fun z ↦ ?_) (h'.linearMap_ext fun z ↦ ?_), hF⟩
  · simp [← hF, ← hG]
  · simp [← hG, ← hF]

/-- Two spaces that uniformise the same `A(R)`, for the same map `A(R) → A(ℂ)` induced by `ψ`,
have the same complex `finrank` (they are even `ℂ`-linearly isomorphic, by
`exists_linearEquiv`). -/
theorem finrank_eq (h : IsUniformization e) (h' : IsUniformization e') :
    finrank ℂ V' = finrank ℂ V :=
  let ⟨F, _⟩ := h.exists_linearEquiv h'
  F.finrank_eq

end Comparison

section Map

/- A second and a third uniformised group scheme `B` and `C`, with homomorphisms `g : A ⟶ B` and
`g' : B ⟶ C`. -/
variable {B C : Over (Spec (.of k))} [GrpObj B] [GrpObj C]
  {V' V'' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup V'']
  [NormedSpace ℂ V''] {e' : V' →+ Additive (Points (R := R) B.hom)}
  {e'' : V'' →+ Additive (Points (R := R) C.hom)}

/-- A homomorphism `g : A ⟶ B` of group schemes lifts to a `ℂ`-linear map between spaces that
uniformise `A` and `B`. -/
private theorem exists_linearMap_map (h : IsUniformization e) (h' : IsUniformization e')
    (g : A ⟶ B) [IsMonHom g] :
    ∃ F : V →ₗ[ℂ] V', ∀ v, (e' (F v)).toMul = map g.left (Over.w g) (e v).toMul := by
  obtain ⟨F, hF⟩ := h'.exists_linearMap ((mapMonoidHom g).toAdditive.comp e) <| by
    simpa [map_mapAlgHom] using (h.isAnalyticFamilyAt 0).map g.left (Over.w g)
  exact ⟨F, fun v ↦ by simp [← hF]⟩

/-- **The linear lift of a homomorphism of uniformised group schemes.** For uniformisations
`e : V → A(R)` and `e' : V' → B(R)` and a homomorphism `g : A ⟶ B` of group schemes, the unique
`ℂ`-linear map `F : V → V'` with `e' (F v) = g (e v)`; see `apply_linearLift` and
`eq_linearLift`. -/
noncomputable def linearLift (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] : V →ₗ[ℂ] V' :=
  (h.exists_linearMap_map h' g).choose

/-- The linear lift of `g` covers the action of `g` on points. -/
@[simp]
theorem apply_linearLift (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] (v : V) :
    e' (h.linearLift h' g v) = .ofMul (map g.left (Over.w g) (e v).toMul) :=
  congrArg Additive.ofMul ((h.exists_linearMap_map h' g).choose_spec v)

/-- The linear lift of `g` is the only `ℂ`-linear map that covers the action of `g` on points. -/
theorem eq_linearLift (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] {F : V →ₗ[ℂ] V'}
    (hF : ∀ v, e' (F v) = .ofMul (map g.left (Over.w g) (e v).toMul)) :
    F = h.linearLift h' g :=
  h'.linearMap_ext fun v ↦ by rw [hF, apply_linearLift]

/-- The linear lift of the identity, for one uniformisation, is the identity. -/
@[simp]
theorem linearLift_id (h : IsUniformization e) : h.linearLift h (𝟙 A) = LinearMap.id :=
  (h.eq_linearLift h (𝟙 A) fun v ↦ by simp).symm

/-- The linear lift of a composite is the composite of the linear lifts. -/
theorem linearLift_comp (h : IsUniformization e) (h' : IsUniformization e')
    (h'' : IsUniformization e'') (g : A ⟶ B) [IsMonHom g] (g' : B ⟶ C) [IsMonHom g'] :
    h.linearLift h'' (g ≫ g') = h'.linearLift h'' g' ∘ₗ h.linearLift h' g :=
  (h.eq_linearLift h'' (g ≫ g') fun v ↦ by simp).symm

/-- The linear lift of a homomorphism maps the kernel of the first uniformisation into the kernel
of the second. -/
theorem linearLift_mem_ker (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] {v : V} (hv : v ∈ e.ker) : h.linearLift h' g v ∈ e'.ker := by
  rw [AddMonoidHom.mem_ker] at hv ⊢
  rw [apply_linearLift, hv, toMul_zero, ← mapMonoidHom_apply, map_one, ofMul_one]

/-- **The index of the kernels under the linear lift of a homomorphism `g`** is the order of the
kernel of `g` on points: the kernel of the first uniformisation has this index in the preimage of
the kernel of the second. Both sides are zero if the kernel of `g` on points is infinite. -/
theorem relIndex_ker_linearLift (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] :
    e.ker.relIndex (e'.ker.comap (h.linearLift h' g).toAddMonoidHom) =
      Nat.card (mapMonoidHom (R := R) g).ker := by
  have hker : e'.ker.comap (h.linearLift h' g).toAddMonoidHom =
      (mapMonoidHom (R := R) g).toAdditive.ker.comap e := by
    ext v
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe,
      apply_linearLift, AddSubgroup.mem_comap, AddMonoidHom.mem_ker,
      MonoidHom.toAdditive_apply_apply, mapMonoidHom_apply]
  rw [hker, AddSubgroup.relIndex_ker, AddSubgroup.map_comap_eq_self_of_surjective h.surjective]
  exact Nat.card_congr (Additive.toMul.subtypeEquiv fun x ↦ by
    rw [AddMonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.toAdditive_apply_apply, ofMul_eq_zero])

/-- The map of kernels induced by a homomorphism `g : A ⟶ B` of uniformised group schemes: the
restriction of its linear lift. -/
noncomputable def latticeMap (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] : e.ker.toIntSubmodule →ₗ[ℤ] e'.ker.toIntSubmodule :=
  ((h.linearLift h' g).restrictScalars ℤ).restrict fun _ hv ↦ h.linearLift_mem_ker h' g hv

/-- The map of kernels is the restriction of the linear lift. -/
theorem latticeMap_def (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] :
    h.latticeMap h' g =
      ((h.linearLift h' g).restrictScalars ℤ).restrict fun _ hv ↦ h.linearLift_mem_ker h' g hv :=
  (rfl)

/-- The map of kernels is the linear lift. -/
@[simp]
theorem coe_latticeMap_apply (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] (x : e.ker.toIntSubmodule) :
    (h.latticeMap h' g x : V') = h.linearLift h' g x :=
  (rfl)

/-- The identity induces the identity of the kernel. -/
@[simp]
theorem latticeMap_id (h : IsUniformization e) : h.latticeMap h (𝟙 A) = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp)

/-- A composite induces the composite of the maps of kernels. -/
theorem latticeMap_comp (h : IsUniformization e) (h' : IsUniformization e')
    (h'' : IsUniformization e'') (g : A ⟶ B) [IsMonHom g] (g' : B ⟶ C) [IsMonHom g'] :
    h.latticeMap h'' (g ≫ g') = h'.latticeMap h'' g' ∘ₗ h.latticeMap h' g :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp [h.linearLift_comp h' h'' g g'])

/-- The linear lift of a product of homomorphisms is the sum of the linear lifts. -/
@[simp]
theorem linearLift_mul (h : IsUniformization e) (h' : IsUniformization e') (g₁ g₂ : A ⟶ B)
    [IsMonHom g₁] [IsMonHom g₂] [IsMonHom (g₁ * g₂)] :
    h.linearLift h' (g₁ * g₂) = h.linearLift h' g₁ + h.linearLift h' g₂ :=
  (h.eq_linearLift h' (g₁ * g₂) fun v ↦ by simp).symm

/-- The linear lift of the `n`-th power of a homomorphism is `n` times the linear lift. -/
@[simp]
theorem linearLift_zpow (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B) (n : ℤ)
    [IsMonHom g] [IsMonHom (g ^ n)] :
    h.linearLift h' (g ^ n) = n • h.linearLift h' g :=
  (h.eq_linearLift h' (g ^ n) fun v ↦ by simp).symm

/-- The linear lift of the inversion of a commutative group scheme is multiplication by `-1`. -/
@[simp]
theorem linearLift_inv [IsCommMonObj A] (h : IsUniformization e) :
    h.linearLift h ι[A] = -LinearMap.id := by
  simpa [← GrpObj.inv_eq_inv] using h.linearLift_zpow h (𝟙 A) (-1)

/-- A product of homomorphisms induces the sum of the maps of kernels. -/
@[simp]
theorem latticeMap_mul (h : IsUniformization e) (h' : IsUniformization e') (g₁ g₂ : A ⟶ B)
    [IsMonHom g₁] [IsMonHom g₂] [IsMonHom (g₁ * g₂)] :
    h.latticeMap h' (g₁ * g₂) = h.latticeMap h' g₁ + h.latticeMap h' g₂ :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp)

/-- The `n`-th power of a homomorphism induces `n` times its map of kernels. -/
@[simp]
theorem latticeMap_zpow (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B) (n : ℤ)
    [IsMonHom g] [IsMonHom (g ^ n)] :
    h.latticeMap h' (g ^ n) = n • h.latticeMap h' g :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp)

/-- The inversion of a commutative group scheme induces multiplication by `-1` on the kernel. -/
@[simp]
theorem latticeMap_inv [IsCommMonObj A] (h : IsUniformization e) :
    h.latticeMap h ι[A] = -LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp)

/-- **The map of kernels determines the action on points**: two homomorphisms of uniformised group
schemes induce the same map of kernels exactly when they agree on `R`-points. -/
theorem latticeMap_eq_iff (h : IsUniformization e) (h' : IsUniformization e') (g₁ g₂ : A ⟶ B)
    [IsMonHom g₁] [IsMonHom g₂] :
    h.latticeMap h' g₁ = h.latticeMap h' g₂ ↔
      ∀ x : Points (R := R) A.hom, map g₁.left (Over.w g₁) x = map g₂.left (Over.w g₂) x := by
  refine ⟨fun hg x ↦ ?_, fun hg ↦ ?_⟩
  · -- The linear lifts agree on the kernel, which spans `V` over `ℝ`.
    have hF : (h.linearLift h' g₁).restrictScalars ℝ = (h.linearLift h' g₂).restrictScalars ℝ :=
      LinearMap.ext_on h.span_ker_eq_top fun v hv ↦ by
        simpa only [coe_latticeMap_apply, LinearMap.restrictScalars_apply] using
          congrArg Subtype.val (LinearMap.congr_fun hg ⟨v, hv⟩)
    obtain ⟨v, hv⟩ := h.surjective (.ofMul x)
    have := congrArg e' (LinearMap.congr_fun hF v)
    simpa [hv] using this
  · have hF : h.linearLift h' g₁ = h.linearLift h' g₂ :=
      h.eq_linearLift h' g₂ fun v ↦ by rw [apply_linearLift, hg]
    exact LinearMap.ext fun x ↦ Subtype.ext (by simp [hF])

end Map

/-- A uniformisation of the complex points is continuous. -/
theorem continuous_of_complex {e : V →+ Additive (Points (R := ℂ) A.hom)}
    (h : IsUniformization e) : Continuous e :=
  continuous_iff_continuousAt.2 fun z ↦ (h.isAnalyticFamilyAt_toMul z).continuousAt

/-- A uniformised group of complex points is connected, being the image of a complex vector
space. -/
theorem connectedSpace_points {e : V →+ Additive (Points (R := ℂ) A.hom)}
    (h : IsUniformization e) : ConnectedSpace (Points (R := ℂ) A.hom) :=
  (Additive.toMul.surjective.comp h.surjective).connectedSpace
    (continuous_toMul.comp h.continuous_of_complex)

/-- The quotient of the source of a uniformisation of the complex points by its kernel is
compact. -/
theorem compactSpace_quotient_ker [FiniteDimensional ℂ V]
    {e : V →+ Additive (Points (R := ℂ) A.hom)} (h : IsUniformization e) :
    CompactSpace (V ⧸ e.ker) :=
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  inferInstance

/-- The bijection `V / ker e ≃ A(ℂ)` induced by a uniformisation of the complex points is
continuous. -/
theorem continuous_quotientKerEquivOfSurjective {e : V →+ Additive (Points (R := ℂ) A.hom)}
    (h : IsUniformization e) :
    Continuous (QuotientAddGroup.quotientKerEquivOfSurjective e h.surjective) :=
  h.continuous_of_complex.quotient_lift _

/-- **The complex points as a torus.** A uniformisation `e` of the complex points of a group
scheme `A`, by a finite-dimensional space `V`, induces an isomorphism of topological groups
`V / ker e ≃ A(ℂ)`. -/
noncomputable def quotientKerEquiv [FiniteDimensional ℂ V]
    {e : V →+ Additive (Points (R := ℂ) A.hom)} (h : IsUniformization e) :
    V ⧸ e.ker ≃ₜ+ Additive (Points (R := ℂ) A.hom) :=
  have := h.compactSpace_quotient_ker
  -- The points are a Kolmogorov topological group, hence Hausdorff.
  have : T2Space (Additive (Points (R := ℂ) A.hom)) :=
    inferInstanceAs (T2Space (Points (R := ℂ) A.hom))
  .ofBijectiveOfCompact _ h.continuous_quotientKerEquivOfSurjective (AddEquiv.bijective _)

/-- The isomorphism `V / ker e ≃ A(ℂ)` sends the class of `v` to `e v`. -/
@[simp]
theorem quotientKerEquiv_mk [FiniteDimensional ℂ V] {e : V →+ Additive (Points (R := ℂ) A.hom)}
    (h : IsUniformization e) (v : V) : h.quotientKerEquiv (QuotientAddGroup.mk v) = e v := by
  have := h.compactSpace_quotient_ker
  have : T2Space (Additive (Points (R := ℂ) A.hom)) :=
    inferInstanceAs (T2Space (Points (R := ℂ) A.hom))
  simp [quotientKerEquiv]

/-- A uniformisation of the complex points is an open quotient map. -/
theorem isOpenQuotientMap [FiniteDimensional ℂ V] {e : V →+ Additive (Points (R := ℂ) A.hom)}
    (h : IsUniformization e) : IsOpenQuotientMap e := by
  have he : ⇑e = h.quotientKerEquiv ∘ QuotientAddGroup.mk := funext fun v ↦ by simp
  rw [he]
  exact h.quotientKerEquiv.toHomeomorph.isOpenQuotientMap.comp
    QuotientAddGroup.isOpenQuotientMap_mk

/-- **The torsion count of a uniformised group.** If `e` uniformises a commutative group scheme
`A` by a finite-dimensional space `V`, then for every integer `m` the `Nat.card` of the points of
`A(R)` killed by `m` is `|m| ^ (2 * dim V)`. For `m ≠ 0` this is the number of such points; for
`m = 0` every point is killed, and since `Nat.card` of an infinite type is `0`, it says that
`A(R)` is infinite unless `V = 0`. -/
theorem natCard_torsionBy [IsCommMonObj A] [FiniteDimensional ℂ V] (h : IsUniformization e)
    (m : ℤ) :
    Nat.card (Submodule.torsionBy ℤ (Additive (Points (R := R) A.hom)) m) =
      m.natAbs ^ (2 * finrank ℂ V) := by
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  exact ZLattice.natCard_torsionBy_of_surjective_of_ker_eq_of_complex e.ker.toIntSubmodule
    h.surjective (AddSubgroup.toIntSubmodule_toAddSubgroup e.ker).symm m

end IsUniformization

end TauCeti.SchemePointTopology
