/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import TauCeti.GroupTheory.CrossedCocycle.Continuous
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.GroupTheory.CrossedCocycle.Splitting
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.PointTopology.NoSmallSubgroups

/-!
# Continuous homomorphisms from profinite groups to a complex L-group

Let a group `W` act on an affine group `G` of finite type through a finite quotient, and let `K` be
`ℂ`, or more generally a normed field with `‖n • x‖ = |n| * ‖x‖` for integers `n`. This file proves
that every continuous homomorphism `φ` from a profinite group to the L-group `G(K) ⋊ W` takes
semisimple values. The group `G(K)` has no small subgroups, so the `G(K)`-coordinate of `φ` is
locally constant and takes finitely many values. The values of `φ` therefore have finite order in
`G ⋊ σ(W)`, and points of finite order are semisimple in characteristic zero.

Let `W` be profinite, for example the absolute Galois group of a field, and let `a : W → G(K)` be a
continuous crossed cocycle. Then `(a(w), w)` is semisimple for every `w`. This is the condition for
an L-homomorphism `(h, w) ↦ (f(h) a(w), w)` between Galois forms of L-groups to be admissible. It
passes to the inflation `a ∘ ι` along any homomorphism `ι : W' → W`, such as the map from the Weil
group to the Galois group.

If `W` is not compact, for example a Weil group, then the values need not be semisimple. If a degree
`d : Γ → ℤ` has profinite kernel, as for the Weil group of a nonarchimedean local field, then it is
enough to test one element of nonzero degree.

The statements are false for `K = ℚ_p`, even for the absolute Galois group of `ℚ_p`: see
`TauCeti.Langlands.LGroup.exists_continuous_not_isSemisimple_padic`. The action of `W` on `G` is not
assumed to be continuous.

## Main results

* `ContinuousMonoidHom.isLocallyConstant_left_lGroup`: the `G(K)`-coordinate of a continuous
  homomorphism from a nonarchimedean group to the L-group is locally constant.
* `ContinuousMonoidHom.isSemisimple_lGroup`: a continuous homomorphism from a profinite group to the
  L-group has semisimple values.
* `ContinuousMonoidHom.forall_isSemisimple_lGroup_iff_of_isCompact_ker`: the criterion for a group
  with a degree.
* `TauCeti.CrossedCocycle.isSemisimple_lGroup_mk` and
  `TauCeti.CrossedCocycle.isSemisimple_lGroup_of_left_eq`: the values `(a(w), w)` for a continuous
  crossed cocycle `a` of a profinite group, and for its inflations.

## References

* A. Borel, *Automorphic L-functions*, §8 and §15.1.
* J. Tate, *Number theoretic background*, §4.
-/

public section

open CategoryTheory WithConv SemidirectProduct
open TauCeti TauCeti.CommHopfAlgCat TauCeti.Langlands TauCeti.Langlands.LGroup

universe u w

namespace ContinuousMonoidHom

/-- The `G(K)`-coordinate of a continuous homomorphism from a nonarchimedean group to the L-group is
locally constant. Here `K` is a normed commutative algebra with `‖n • x‖ = |n| * ‖x‖` for integers
`n`, for example `ℂ`. -/
theorem isLocallyConstant_left_lGroup {k : Type u} [CommRing k] {K : Type w} [NormedCommRing K]
    [NormSMulClass ℤ K] [Algebra k K] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    {W : Type*} [Group W] [TopologicalSpace W] {σ : W →* Aut H} [Finite σ.range] {Γ : Type*}
    [Group Γ] [TopologicalSpace Γ] [NonarchimedeanGroup Γ] (φ : Γ →ₜ* LGroup σ K) :
    IsLocallyConstant fun γ ↦ (φ γ).left := by
  have : (pointsAction σ K).ker.FiniteIndex :=
    Subgroup.finiteIndex_of_le (ker_le_ker_pointsAction σ K)
  have : ((pointsAction σ K).comp (rightHom.comp (φ : Γ →* LGroup σ K))).ker.FiniteIndex := by
    rw [← MonoidHom.comap_ker]
    infer_instance
  let c := CrossedCocycle.ofSemidirectHom (φ : Γ →* LGroup σ K) rfl
  have hc (γ : Γ) : c γ = (φ γ).left := CrossedCocycle.ofSemidirectHom_apply ..
  have h : IsLocallyConstant c := CrossedCocycle.isLocallyConstant_of_hasNoSmallSubgroups
    ((continuous_left.comp φ.continuous).congr fun γ ↦ (hc γ).symm)
    PointTopology.hasNoSmallSubgroups
  exact funext hc ▸ h

end ContinuousMonoidHom

variable {k K : Type u} [Field k] [NormedField K] [NormSMulClass ℤ K] [Algebra k K]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {W : Type*} [Group W]
  [TopologicalSpace W] {σ : W →* Aut H} [Finite σ.range]

namespace ContinuousMonoidHom

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- **Continuous homomorphisms from a profinite group to a complex L-group have semisimple
values.** -/
theorem isSemisimple_lGroup [NonarchimedeanGroup Γ] [CompactSpace Γ] (φ : Γ →ₜ* LGroup σ K)
    (γ : Γ) : IsSemisimple (φ γ) := by
  have := charZero_of_normSMulClass_int K
  refine isSemisimple_of_finite_image_left (S := φ.range) ?_ ⟨γ, rfl⟩
  rw [MonoidHom.coe_range, ← Set.range_comp]
  exact φ.isLocallyConstant_left_lGroup.range_finite

/-- **Semisimplicity can be tested on one element.** Let `d` be a degree on `Γ` with profinite
kernel, such as the degree on the Weil group of a nonarchimedean local field. All values of a
continuous homomorphism from `Γ` to a complex L-group are semisimple as soon as its value at one
element of nonzero degree is. -/
theorem forall_isSemisimple_lGroup_iff_of_isCompact_ker (φ : Γ →ₜ* LGroup σ K)
    (d : Γ →* Multiplicative ℤ) (hd : IsCompact (d.ker : Set Γ)) [NonarchimedeanGroup d.ker]
    {γ₀ : Γ} (hγ₀ : d γ₀ ≠ 1) :
    (∀ γ, IsSemisimple (φ γ)) ↔ IsSemisimple (φ γ₀) := by
  have := charZero_of_normSMulClass_int K
  have := isCompact_iff_compactSpace.1 hd
  let ι : d.ker →ₜ* Γ := TauCeti.ContinuousMonoidHom.subgroupSubtype d.ker
  refine MonoidHom.forall_isSemisimple_lGroup_iff_of_finite_image_ker (φ : Γ →* LGroup σ K) d
    ((φ.comp ι).isLocallyConstant_left_lGroup.range_finite.subset ?_) hγ₀
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨⟨γ, hγ⟩, by simp [ι]⟩

end ContinuousMonoidHom

namespace TauCeti.CrossedCocycle

variable [NonarchimedeanGroup W] [CompactSpace W] {a : CrossedCocycle (pointsAction σ K)}

/-- **Continuous crossed cocycles of a profinite group have semisimple values in a complex
L-group**: if `a : W → G(K)` is a continuous crossed cocycle, then `(a(w), w)` is semisimple. -/
theorem isSemisimple_lGroup_mk (ha : Continuous a) (w : W) :
    IsSemisimple (⟨a w, w⟩ : LGroup σ K) := by
  let φ : W →ₜ* LGroup σ K := ⟨a.toSemidirectHom (η := .id W),
    (ha.semidirectProduct_mk continuous_id).congr fun w ↦
      SemidirectProduct.ext (by simp) (by simp)⟩
  have hφ : φ w = ⟨a w, w⟩ := SemidirectProduct.ext (by simp [φ]) (by simp [φ])
  exact hφ ▸ φ.isSemisimple_lGroup w

/-- **Inflations of continuous crossed cocycles of a profinite group have semisimple values in a
complex L-group.** Here `ι : W' → W` is any homomorphism, for example the map from the Weil group to
the absolute Galois group, and the elements `x = (a(ι(w)), w)` of the L-group with the action of
`W'` are semisimple. -/
theorem isSemisimple_lGroup_of_left_eq (ha : Continuous a) {W' : Type*} [Group W'] (ι : W' →* W)
    [Finite (σ.comp ι).range] {x : LGroup (σ.comp ι) K} (hx : x.left = a (ι x.right)) :
    IsSemisimple x := by
  have := charZero_of_normSMulClass_int K
  have hσ (w : W') : (σ (ι w)).asIso.hom ≫ 𝟙 H = 𝟙 H ≫ ((σ.comp ι) w).asIso.hom := by simp
  have hmap : LGroup.map (𝟙 H) ι hσ K x = ⟨a (ι x.right), ι x.right⟩ :=
    SemidirectProduct.ext (by simp [hx]) (by simp)
  refine (isSemisimple_map_iff_of_surjective hσ Function.surjective_id
    (σ.range.natCast_orderOf_ne_zero ⟨_, rfl⟩ (NeZero.ne _))).1 ?_
  rw [hmap]
  exact isSemisimple_lGroup_mk ha _

end TauCeti.CrossedCocycle
