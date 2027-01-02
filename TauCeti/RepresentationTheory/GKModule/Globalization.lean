/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Continuous.Intertwining

/-!
# Realizing a (𝔤, K)-module in a normed representation

A globalization identifies the given module with the `K`-finite vectors of a continuous
representation of the full group. The identification intertwines the action of `K`.
Differentiating the orbit in the ambient normed space gives the action of the real
Lie algebra of the group.

Here `K` is any group with a homomorphism `j : K → G`, such as `K.subtype` for a subgroup `K` of
`G`, or the inclusion `O(n) → GL(n, ℝ)`. For a real reductive group take a maximal compact
subgroup, the complexified Lie algebra and the inclusion of the real Lie algebra.
Unitary or Banach globalizations impose further conditions on the representation
and its space.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §§1 and 4.1, on G-continuous norms and
  the module of K-finite vectors. See also [arXiv:0812.1684](https://arxiv.org/abs/0812.1684).
-/

public section

open scoped ContDiff Manifold
open Manifold

namespace TauCeti.GKModule

variable {k 𝔤 : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Module ℝ 𝔤]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {K : Type*} [Monoid K] {j : K →* G} {Ad : Representation k K 𝔤} [Ad.IsLieAction]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Module k W]

/-- The representation `π` of `G` globalizes `M` via the intertwiner `f`. The group `K` acts on the
space of `π` through the homomorphism `j : K → G`.
The real-linear map `ι` specifies how the real Lie algebra of `G` acts on `M`.
The represented module consists of all the `K`-finite vectors. -/
structure IsGlobalization (M : GKModule Ad V) (ι : GroupLieAlgebra I G →ₗ[ℝ] 𝔤)
    (π : ContRepresentation k G W)
    (f : M.ρ.IntertwiningMap (π.restrict j).toRepresentation) : Prop where
  /-- The whole group acts continuously. -/
  continuous : Continuous fun p : G × W ↦ π p.1 p.2
  /-- The module embeds. -/
  injective : Function.Injective f
  /-- Its image is dense in the ambient space. -/
  dense : DenseRange f
  /-- Every `K`-finite vector occurs. The converse follows from equivariance. -/
  exists_eq_of_isGFinite : ∀ w, (π.restrict j).toRepresentation.IsGFinite w → ∃ v, f v = w
  /-- Each vector of the module has a smooth orbit. -/
  smooth : ∀ v, ContRepresentation.IsLieSmoothVector I π (f v)
  /-- The derivative of the orbit at the identity in direction `X` gives the action of `ι X`. -/
  mfderiv_orbit_eq : ∀ (X : GroupLieAlgebra I G) v,
    mfderiv I 𝓘(ℝ, W) (fun g ↦ π g (f v)) 1 X = f ⁅ι X, v⁆

variable {M : GKModule Ad V} {ι : GroupLieAlgebra I G →ₗ[ℝ] 𝔤} {π : ContRepresentation k G W}
  {f : M.ρ.IntertwiningMap (π.restrict j).toRepresentation}

namespace IsGlobalization

/-- The image is precisely the `K`-finite submodule. -/
theorem range_eq (h : M.IsGlobalization ι π f) :
    LinearMap.range f.toLinearMap = (π.restrict j).toRepresentation.gFiniteSubmodule := by
  ext w
  rw [Representation.mem_gFiniteSubmodule, LinearMap.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    rw [Representation.IntertwiningMap.toLinearMap_apply]
    exact Representation.IsGFinite.map f (M.isGFinite v)
  · exact h.exists_eq_of_isGFinite w

/-- The `K`-equivariant linear isomorphism induced by `f` from `M` onto the
subrepresentation of `K`-finite vectors of `π`. -/
noncomputable def equiv (h : M.IsGlobalization ι π f) :
    M.ρ.Equiv (π.restrict j).toRepresentation.gFiniteSubrepresentation.toRepresentation :=
  f.equivOfRange h.injective (by
    rw [Representation.toSubmodule_gFiniteSubrepresentation]
    exact h.range_eq)

@[simp]
theorem equiv_apply (h : M.IsGlobalization ι π f) (v : V) :
    (h.equiv v : W) = f v := by
  simp [equiv]

/-- The inverse intertwiner sends a `K`-finite vector to its unique preimage in the module. -/
@[simp]
theorem apply_equiv_symm (h : M.IsGlobalization ι π f)
    (w : (π.restrict j).toRepresentation.gFiniteSubrepresentation.toSubmodule) :
    f (h.equiv.symm w) = w := by
  rw [← h.equiv_apply, Representation.Equiv.apply_symm_apply]

section LieGroup

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- At `f v`, the derived action of `X` is the image under `f` of the action on `v`
through `ι` of the value of `X` at the identity. -/
theorem lieDerivative_eq (h : M.IsGlobalization ι π f) (X : LeftInvariantDerivation I G) (v : V) :
    ContRepresentation.lieDerivative π X (f v) =
      f ⁅ι (leftInvariantDerivationEquivGroupLieAlgebra
        BoundarylessManifold.isInteriorPoint X), v⁆ := by
  have hx := (h.smooth v).apply_lieDerivative X 1
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    mulInvariantVectorField_one, h.mfderiv_orbit_eq] at hx
  simpa using hx

end LieGroup


/-- Every `K`-finite vector of this globalization is smooth. -/
theorem isLieSmoothVector (h : M.IsGlobalization ι π f) {w : W}
    (hw : (π.restrict j).toRepresentation.IsGFinite w) :
    ContRepresentation.IsLieSmoothVector I π w := by
  obtain ⟨v, rfl⟩ := h.exists_eq_of_isGFinite w hw
  exact h.smooth v

variable {U : Type*} [AddCommGroup U] [Module k U] [LieRingModule 𝔤 U] [LieModule k 𝔤 U]
  {N : GKModule Ad U}

/-- Changing the model of the module by a bijective morphism preserves globalization. -/
theorem comp (h : M.IsGlobalization ι π f) (e : N.Hom M) (he : Function.Bijective e) :
    N.IsGlobalization ι π (f.comp e.toIntertwiningMap) := by
  have heq : ⇑(f.comp e.toIntertwiningMap) = f ∘ e := by
    funext u
    simp only [Representation.IntertwiningMap.comp_apply, Hom.coe_toIntertwiningMap,
      Function.comp_apply]
  refine ⟨h.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact h.injective.comp he.1
  · rw [heq, DenseRange, Set.range_comp, he.2.range_eq, Set.image_univ]
    exact h.dense
  · intro w hw
    obtain ⟨v, hv⟩ := h.exists_eq_of_isGFinite w hw
    obtain ⟨u, rfl⟩ := he.2 v
    exact ⟨u, by rw [heq, Function.comp_apply, hv]⟩
  · intro u
    rw [heq, Function.comp_apply]
    exact h.smooth (e u)
  · intro X u
    rw [heq]
    exact (h.mfderiv_orbit_eq X (e u)).trans (congrArg f (e.map_lie (ι X) u).symm)

/-- A continuous equivalence on the ambient spaces transports a globalization.
The original identification of the compact-finite vectors is followed by the equivalence. -/
theorem postcomp {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [Module k W']
    {ρ : ContRepresentation k G W'} (h : M.IsGlobalization ι π f) (e : π.Equiv ρ) :
    M.IsGlobalization ι ρ ((e.toContIntertwiningMap.restrict j).toIntertwiningMap.comp f) := by
  let T := e.toContIntertwiningMap
  have ht : ⇑(T.restrict j).toIntertwiningMap = e := by
    funext x
    rw [ContIntertwiningMap.toIntertwiningMap_apply, ContIntertwiningMap.restrict_apply]
    exact congrFun e.coe_toContIntertwiningMap x
  have heq : ⇑((T.restrict j).toIntertwiningMap.comp f) = e ∘ f := by
    funext v
    rw [Representation.IntertwiningMap.comp_apply, ht, Function.comp_apply]
  have horbit (w : W) : (fun g ↦ ρ g (e w)) = T.toRealContinuousLinearMap ∘ fun g ↦ π g w := by
    funext g
    rw [Function.comp_apply, T.toRealContinuousLinearMap_apply, T.isIntertwining,
      show ⇑T = e from e.coe_toContIntertwiningMap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc := e.toContinuousLinearEquiv.continuous.comp
      (h.continuous.comp (continuous_fst.prodMk
        (e.toContinuousLinearEquiv.symm.continuous.comp continuous_snd)))
    refine hc.congr fun ⟨g, w⟩ ↦ ?_
    change e (π g (e.symm w)) = ρ g w
    rw [← e.coe_toContIntertwiningMap, ContIntertwiningMap.isIntertwining,
      e.coe_toContIntertwiningMap, e.apply_symm_apply]
  · rw [heq]
    exact (EquivLike.injective e).comp h.injective
  · rw [heq]
    exact (EquivLike.surjective e).denseRange.comp h.dense e.toContinuousLinearEquiv.continuous
  · intro w hw
    obtain ⟨u, rfl⟩ := EquivLike.surjective e w
    have hi : Function.Injective (T.restrict j).toIntertwiningMap := ht ▸ EquivLike.injective e
    obtain ⟨v, rfl⟩ := h.exists_eq_of_isGFinite u
      (Representation.IsGFinite.of_injective _ hi (by rwa [ht]))
    exact ⟨v, by rw [heq, Function.comp_apply]⟩
  · intro v
    rw [heq, Function.comp_apply, ← e.coe_toContIntertwiningMap]
    exact T.isLieSmoothVector_map (h.smooth v)
  · intro X v
    have hd := ((ContRepresentation.isLieSmoothVector_iff I π).mp
      (h.smooth v)).mdifferentiableAt (x := 1) (by simp)
    rw [heq, Function.comp_apply, Function.comp_apply]
    -- The target is a normed vector space, so we identify each tangent space with it.
    change mvfderiv I (fun g ↦ ρ g (e (f v))) 1 X = _
    rw [horbit, mvfderiv_comp_apply (1 : G)
      T.toRealContinuousLinearMap.mdifferentiableAt hd, h.mfderiv_orbit_eq,
      mvfderiv_eq_fderiv, T.toRealContinuousLinearMap.hasFDerivAt.fderiv]
    exact (T.toRealContinuousLinearMap_apply (f ⁅ι X, v⁆)).trans
      (congrFun e.coe_toContIntertwiningMap _)

end IsGlobalization

end TauCeti.GKModule
