/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# Fixed linear forms as pairings with fixed vectors

Let `ρ` be a smooth representation over a field with an involution, for instance a unitary
representation over `ℂ`, and let `B` be a definite invariant sesquilinear form on `ρ`. Let `K` be a
compact subgroup for which the space of vectors fixed by `K` is finite-dimensional. Then the
linear forms on `ρ` fixed by `K` are the pairings `B v` with the vectors `v` fixed by `K`. This
holds on the fixed vectors by dimension. A linear form fixed by `K` that vanishes on the fixed
vectors is zero, because on the finite-dimensional span of a `K`-orbit it is the pairing with a
fixed vector.

If the pro-order of `K` is invertible in the field, the same holds for every invariant form which
separates the vectors in its second variable, because averaging over `K` projects onto the vectors
fixed by `K`.

## Main results

* `Representation.IsInvariantSesqForm.eq_zero_of_forall_le_stabilizer`: a fixed linear form is
  zero if it vanishes on the fixed vectors.
* `Representation.IsInvariantSesqForm.exists_forall_apply_eq`: for a definite invariant
  sesquilinear form on a smooth representation, a linear form fixed by a compact subgroup `K`
  with finite-dimensional space of fixed vectors is the pairing with a vector fixed by `K`.
* `Representation.IsInvariantSesqForm.exists_forall_apply_eq_of_separatingRight`: the same for an
  invariant form that separates vectors in its second variable, if the pro-order of `K` is
  invertible in the field.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, pp. 22–26.
-/

public section

open Module

namespace Representation.IsInvariantSesqForm

variable {k G V : Type*} [Field k] [StarRing k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
  {B : V →ₗ⋆[k] V →ₗ[k] k}

/-- A linear form fixed by a compact subgroup `K` is zero if it vanishes on the vectors fixed
by `K`, for a smooth representation with a definite invariant sesquilinear form. -/
theorem eq_zero_of_forall_le_stabilizer [IsSmooth ρ] (hB : IsInvariantSesqForm ρ B)
    (hdef : ∀ x, x ≠ 0 → B x x ≠ 0) (K : Subgroup G) [CompactSpace K] {l : Dual k V}
    (hl : K ≤ ρ.dual.stabilizer l)
    (h0 : ∀ v, K ≤ ρ.stabilizer v → l v = 0) : l = 0 := by
  ext w
  have : SeparatelyContinuousMul K := K.toSubmonoid.separatelyContinuousMul
  let σ : Representation k K V := ρ.comp K.subtype
  have : IsSmooth σ := IsSmooth.comp continuous_subtypeVal
  -- The span `W` of the orbit of `w` is finite-dimensional, so `l` is a pairing on `W`.
  let W := Submodule.span k (Set.range fun g : K ↦ σ g w)
  have : Finite (K ⧸ σ.stabilizer w) := Subgroup.finite_quotient_of_finiteIndex
  have : FiniteDimensional k W :=
    FiniteDimensional.span_of_finite k (σ.range_orbitMap w ▸ Set.finite_range _)
  have hW : ∀ x : W, x ≠ 0 → (B.comp W.subtype).compl₂ W.subtype x x ≠ 0 :=
    fun x hx ↦ hdef x (Subtype.coe_ne_coe.2 hx)
  obtain ⟨v, hv⟩ := (LinearMap.bijective_of_apply_self_ne_zero hW).2 (l ∘ₗ W.subtype)
  replace hv (x : V) (hx : x ∈ W) : B v x = l x := LinearMap.congr_fun hv ⟨x, hx⟩
  -- The vector `v` is unique, so it is fixed by `K`.
  have hvK : K ≤ ρ.stabilizer v := fun g hg ↦ mem_stabilizer.2 <| by
    refine congrArg Subtype.val (LinearMap.eq_of_forall_sesq_eq hW
      (u := ⟨ρ g v, σ.apply_mem_span_range_apply w ⟨g, hg⟩ v.property⟩) (v := v) fun x ↦ ?_)
    have hx : ρ g⁻¹ x ∈ W := σ.apply_mem_span_range_apply w ⟨g⁻¹, inv_mem hg⟩ x.property
    have hlx := mem_stabilizer_dual_iff.1 (hl (inv_mem hg)) (x : V)
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [hB.apply_left, hv _ hx, hv _ x.property, hlx]
  have hv0 : (v : V) = 0 := not_not.1 fun h ↦ hdef v h ((hv v v.property).trans (h0 v hvK))
  rw [← hv w (Submodule.subset_span ⟨1, by simp⟩), hv0, map_zero]

/-- **Fixed linear forms are pairings with fixed vectors.** Let `B` be a definite invariant
sesquilinear form on a smooth representation `ρ`. If the vectors fixed by the compact subgroup
`K` form a finite-dimensional space, then each linear form fixed by `K` is the pairing `B v` with a
vector `v` fixed by `K`. -/
theorem exists_forall_apply_eq [IsSmooth ρ] (hB : IsInvariantSesqForm ρ B)
    (hdef : ∀ x, x ≠ 0 → B x x ≠ 0) (K : Subgroup G) [CompactSpace K]
    [FiniteDimensional k (invariants (ρ.comp K.subtype))] {l : Dual k V}
    (hl : K ≤ ρ.dual.stabilizer l) :
    ∃ v, K ≤ ρ.stabilizer v ∧ ∀ w, B v w = l w := by
  let F := invariants (ρ.comp K.subtype)
  -- The form is definite on `F`, so each linear form on `F` is the pairing with a vector of `F`.
  obtain ⟨u, hu⟩ := (LinearMap.bijective_of_apply_self_ne_zero
    (B := (B.comp F.subtype).compl₂ F.subtype)
    fun x hx ↦ hdef x (Subtype.coe_ne_coe.2 hx)).2 (l ∘ₗ F.subtype)
  have huK := mem_invariants_comp_subtype_iff.1 u.property
  refine ⟨u, huK, fun w ↦ sub_eq_zero.1 (LinearMap.congr_fun
    (hB.eq_zero_of_forall_le_stabilizer hdef K (l := B u - l) (fun g hg ↦ ?_) fun v hv ↦ ?_) w)⟩
  · have hBu : ρ.dual g (B u) = B u := LinearMap.ext fun x ↦ by
      rw [dual_apply, Dual.transpose_apply, LinearMap.comp_apply, ← hB.apply_left,
        mem_stabilizer.1 (huK hg)]
    rw [mem_stabilizer, map_sub, hBu, mem_stabilizer.1 (hl hg)]
  · exact sub_eq_zero.2 (LinearMap.congr_fun hu ⟨v, mem_invariants_comp_subtype_iff.2 hv⟩)

/-- **Fixed linear forms are pairings with fixed vectors, for a form separating on the right.** Let
`B` be an invariant sesquilinear form on a smooth representation `ρ` which separates the vectors in
its second variable. If the compact subgroup `K` has pro-order invertible in the field and the
vectors fixed by `K` form a finite-dimensional space, then each linear form fixed by `K` is the
pairing `B v` with a vector `v` fixed by `K`. For a definite form no condition on the pro-order is
needed, by `Representation.IsInvariantSesqForm.exists_forall_apply_eq`. -/
theorem exists_forall_apply_eq_of_separatingRight [IsSmooth ρ] (hB : IsInvariantSesqForm ρ B)
    (hr : B.SeparatingRight) (K : Subgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K)
    [FiniteDimensional k (invariants (ρ.comp K.subtype))] {l : Dual k V}
    (hl : K ≤ ρ.dual.stabilizer l) :
    ∃ v, K ≤ ρ.stabilizer v ∧ ∀ w, B v w = l w := by
  let σ : Representation k K V := ρ.comp K.subtype
  have : IsSmooth σ := IsSmooth.comp continuous_subtypeVal
  -- Both `l` and the pairings with vectors fixed by `K` are determined by their values on the
  -- space `F` of vectors fixed by `K`, onto which the average `e` over `K` projects.
  let e := σ.smoothAverage hK
  let F := invariants σ
  have hBe (y z : V) : B y (e z) = B (e y) z :=
    σ.isSelfAdjoint_smoothAverage hK B (fun j y z ↦ hB.apply j y z) z y
  have heF (z : V) (hz : z ∈ F) : e z = z := σ.smoothAverage_apply_of_mem_invariants hK hz
  have hD : (B.domRestrict₁₂ F F).SeparatingRight := fun u hu ↦ Subtype.ext <| hr u fun y ↦ by
    rw [← heF u u.property, hBe]
    simpa only [LinearMap.domRestrict₁₂_apply] using
      hu ⟨e y, σ.smoothAverage_apply_mem_invariants hK y⟩
  obtain ⟨v, hv⟩ := hD.surjective (l ∘ₗ F.subtype)
  have hv' (w : V) : B v (e w) = l (e w) := by
    simpa only [LinearMap.domRestrict₁₂_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      using LinearMap.congr_fun hv ⟨e w, σ.smoothAverage_apply_mem_invariants hK w⟩
  refine ⟨v, mem_invariants_comp_subtype_iff.1 v.property, fun w ↦ ?_⟩
  rw [← heF v v.property, ← hBe, hv']
  exact σ.map_smoothAverage_of_forall_apply_eq hK l fun g ↦ by
    simpa [σ] using mem_stabilizer_dual_iff.1 (hl g.property) w

end Representation.IsInvariantSesqForm
