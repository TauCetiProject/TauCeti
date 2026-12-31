/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Analysis.InnerProductSpace.PairingSpace
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# Invariant sesquilinear forms on smooth representations

Let `ρ` be a smooth representation over a field with an involution, for instance a unitary
representation over `ℂ`, and let `B` be a definite invariant sesquilinear form on `ρ`. Let `K` be a
compact subgroup for which the space of vectors fixed by `K` is finite-dimensional. Then the
linear forms on `ρ` fixed by `K` are the pairings `B v` with the vectors `v` fixed by `K`. This
holds on the fixed vectors by dimension. A linear form fixed by `K` that vanishes on the fixed
vectors is zero, because on the finite-dimensional span of a `K`-orbit it is the pairing with a
fixed vector.

If `ρ` is irreducible and admissible over an algebraically closed field, and the group has a
compact open subgroup of pro-order invertible in the field, then a nonzero invariant sesquilinear
form `B` is unique up to a scalar. It is nondegenerate, and averaging over a small compact open
subgroup shows that each invariant form is `(x, y) ↦ B (T x) y` for an endomorphism `T` of `ρ`,
which is a scalar by Schur's lemma.

## Main results

* `Representation.IsInvariantSesqForm.eq_zero_of_forall_le_stabilizer`: a fixed linear form is
  zero if it vanishes on the fixed vectors.
* `Representation.IsInvariantSesqForm.exists_forall_apply_eq`: for a definite invariant
  sesquilinear form on a smooth representation, a linear form fixed by a compact subgroup `K`
  with finite-dimensional space of fixed vectors is the pairing with a vector fixed by `K`.
* `Representation.IsInvariantSesqForm.exists_forall_apply_eq_of_separatingRight`: the same for an
  invariant form that separates vectors in its second variable, if the pro-order of `K` is
  invertible in the field.
* `Representation.IsInvariantSesqForm.exists_eq_smul`: every invariant sesquilinear form on an
  irreducible admissible representation over an algebraically closed field is a multiple of a given
  nonzero one, if the group has a compact open subgroup of pro-order invertible in the field.
* `Representation.IsInvariantSesqForm.exists_pos_eq_smul`: over `ℂ`, two positive definite invariant
  forms on an irreducible admissible representation of a group with a compact open subgroup differ
  by a positive scalar.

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

/-- **Invariant sesquilinear forms on an irreducible admissible representation are unique up to a
scalar**, over an algebraically closed field and for a group with a compact open subgroup of
pro-order invertible in the field: if `B` is a nonzero invariant form, then every invariant form `H`
is a multiple of `B`. -/
theorem exists_eq_smul [IsAlgClosed k] [ρ.IsIrreducible] [IsAdmissible ρ]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.HasUnitProOrder k U)
    (hB : IsInvariantSesqForm ρ B) (hB0 : B ≠ 0) {H : V →ₗ⋆[k] V →ₗ[k] k}
    (hH : IsInvariantSesqForm ρ H) : ∃ c : k, H = c • B := by
  obtain ⟨hl, hr⟩ := hB.nondegenerate hB0
  obtain ⟨U, hU, hUk⟩ := hG
  have hinj : Function.Injective B :=
    LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 hl)
  -- Each linear form `H x` is the pairing `B v` with some `v`.
  have hrange (x : V) : H x ∈ LinearMap.range B := by
    obtain ⟨J, hJ, hJk, hJx⟩ := exists_openSubgroup_forall_apply_eq_self_of_mem_smoothVectors ρ hU
      hUk (IsSmooth.mem_smoothVectors x)
    have : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.1 hJ
    have := IsAdmissible.finite_invariants (ρ := ρ) J hJ
    obtain ⟨v, -, hv⟩ := hB.exists_forall_apply_eq_of_separatingRight hr J.toSubgroup hJk
      (l := H x) fun g hg ↦ mem_stabilizer_dual_iff.2 fun y ↦ by
        simpa only [hJx g hg] using hH.apply g x y
    exact ⟨v, LinearMap.ext hv⟩
  let T : V →ₗ[k] V :=
    (LinearEquiv.ofInjective B hinj).symm.toLinearMap.comp
      (H.codRestrict (LinearMap.range B) hrange)
  have hT (x : V) : B (T x) = H x := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ofInjective_symm_apply (h := hinj), LinearMap.codRestrict_apply]
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible ⟨U, hU⟩).2
    (T.intertwiningMap_of_isIntertwiningMap ρ ρ fun g x ↦ hinj (LinearMap.ext fun y ↦ by
      rw [hT, hH.apply_left, hB.apply_left, hT]))
  refine ⟨starRingEnd k c, LinearMap.ext₂ fun x y ↦ ?_⟩
  have hx : T x = c • x := by
    simpa [IntertwiningMap.algebraMap_apply] using (DFunLike.congr_fun hc x).symm
  rw [← hT, hx, LinearMap.map_smulₛₗ₂, LinearMap.smul_apply, LinearMap.smul_apply]

omit [Field k] [StarRing k] [Module k V] in
/-- **Positive definite invariant forms on an irreducible admissible complex representation are
unique up to a positive scalar**, for a group with a compact open subgroup. -/
theorem exists_pos_eq_smul [Module ℂ V] {ρ : Representation ℂ G V} [ρ.IsIrreducible]
    [IsAdmissible ρ] (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    {B H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} [B.IsPosDef] [H.IsPosDef] (hB : IsInvariantSesqForm ρ B)
    (hH : IsInvariantSesqForm ρ H) : ∃ c : ℝ, 0 < c ∧ H = (c : ℂ) • B := by
  open scoped ComplexOrder in
  have := IsIrreducible.nontrivial (ρ := ρ) inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨c, rfl⟩ := hB.exists_eq_smul (hG.imp fun _ hU ↦ ⟨hU, hU.hasUnitProOrder_of_algebra ℚ⟩)
    (LinearMap.IsPosDef.ne_zero B) hH
  obtain ⟨c, hc, rfl⟩ := RCLike.pos_iff_exists_ofReal.1 <| pos_of_mul_pos_left
    (LinearMap.IsPosDef.apply_self_pos (P := c • B) hx)
    (LinearMap.IsPosDef.apply_self_pos (P := B) hx).le
  exact ⟨c, hc, rfl⟩

end Representation.IsInvariantSesqForm
