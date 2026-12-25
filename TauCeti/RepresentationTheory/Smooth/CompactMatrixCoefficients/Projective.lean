/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.Projective
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.OfMulAction.SesquilinearForm
import TauCeti.RepresentationTheory.Smooth.Dual.Annihilator
import TauCeti.RepresentationTheory.Smooth.Dual.Exact

/-!
# Irreducible compact representations are projective and injective

Let `ρ` be a smooth representation of a topological group `G` with compactly supported matrix
coefficients. For an open subgroup `K` and a linear form `l` fixed by `K`, the matrix coefficients
of `l` give an intertwining map `w ↦ ∑ l (ρ(g⁻¹) w) [g K]` from `ρ` to the permutation
representation on `G ⧸ K` (`Representation.cosetMatrixCoefficient`).

Over `ℝ` or `ℂ`, if `ρ` is irreducible and admissible, `K` is compact and `l ≠ 0`, this map has a
left inverse `[g K] ↦ ρ(g) v` for a suitable vector `v` fixed by `K`. So `ρ` is a direct summand of
the permutation representation on `G ⧸ K`, which is projective. The smooth dual of `ρ` is again
irreducible and compact, and therefore `ρ` is injective as well.

## Main definitions

* `Representation.cosetMatrixCoefficient`: the intertwining map to the permutation representation
  on `G ⧸ K` given by the matrix coefficients of a linear form fixed by `K`.

## Main results

* `Representation.exists_cosetLift_comp_cosetMatrixCoefficient_eq_id`: for an irreducible compact
  representation over `ℝ` or `ℂ`, this map has a left inverse.
* `TauCeti.SmoothRep.projective_of_hasCompactMatrixCoefficients` and
  `TauCeti.SmoothRep.injective_of_hasCompactMatrixCoefficients`: an irreducible compact
  representation over `ℝ` or `ℂ` is projective and injective among the smooth representations.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, pp. 22–26.
-/

public section

open Function Module Set
open MonoidAlgebra (sesqForm sesqForm_self_eq_zero sesqForm_single_right star_sesqForm)
open scoped MonoidAlgebra ComplexOrder

namespace Representation

section Coset

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] (ρ : Representation A G V) [HasCompactMatrixCoefficients ρ]
  (K : OpenSubgroup G) (l : Dual A V) (hl : (K : Subgroup G) ≤ ρ.dual.stabilizer l)

omit [IsTopologicalGroup G] [HasCompactMatrixCoefficients ρ] in
include hl in
private theorem apply_out_inv_apply (g : G) (w : V) :
    l (ρ (g : G ⧸ (K : Subgroup G)).out⁻¹ w) = l (ρ g⁻¹ w) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K : Subgroup G) g
  have h : ρ.dual k l = l := mem_stabilizer.1 (hl k.property)
  rw [hk, mul_inv_rev, map_mul, mul_apply_eq_comp]
  simpa only [dual_apply, Dual.transpose_apply, LinearMap.comp_apply] using
    LinearMap.congr_fun h (ρ g⁻¹ w)

include hl in
private theorem finite_support_coset (w : V) :
    (support fun x : G ⧸ (K : Subgroup G) ↦ l (ρ x.out⁻¹ w)).Finite := by
  have hs : l ∈ ρ.dual.smoothVectors := mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, hl⟩
  have hc := (HasCompactMatrixCoefficients.hasCompactSupport_matrixCoefficient hs w).isCompact
  have : DiscreteTopology (G ⧸ (K : Subgroup G)) := QuotientGroup.discreteTopology K.isOpen
  refine ((hc.inv.image QuotientGroup.continuous_mk).finite_of_discrete).subset fun x hx ↦
    ⟨x.out, ?_, x.out_eq'⟩
  exact Set.mem_inv.2 (subset_tsupport _ <| by
    simpa only [mem_support, matrixCoefficient_apply] using hx)

/-- For a compact representation `ρ` and a linear form `l` fixed by the open subgroup `K`, the
intertwining map from `ρ` to the permutation representation on `G ⧸ K` whose value at `w` has the
coefficient `l (ρ g⁻¹ w)` at the coset `g K`. -/
noncomputable def cosetMatrixCoefficient :
    IntertwiningMap ρ (ofMulAction A G (G ⧸ (K : Subgroup G))) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap ρ _
    { toFun w := .ofCoeff (Finsupp.ofSupportFinite _ (finite_support_coset ρ K l hl w))
      map_add' _ _ := by ext; simp [Finsupp.ofSupportFinite_coe]
      map_smul' _ _ := by ext; simp [Finsupp.ofSupportFinite_coe] }
    fun g w ↦ by
      ext x
      induction x using QuotientGroup.induction_on with | H h =>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_ofMulAction, MonoidAlgebra.coeff_ofCoeff,
        Finsupp.ofSupportFinite_coe, MulAction.Quotient.smul_coe, smul_eq_mul,
        apply_out_inv_apply ρ K l hl, mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]

@[simp]
theorem coeff_cosetMatrixCoefficient_apply (w : V) (g : G) :
    (ρ.cosetMatrixCoefficient K l hl w).coeff (g : G ⧸ (K : Subgroup G)) = l (ρ g⁻¹ w) := by
  simp [cosetMatrixCoefficient, Finsupp.ofSupportFinite_coe, apply_out_inv_apply ρ K l hl]

/-- The map given by the matrix coefficients of `l` is zero only for `l = 0`. -/
@[simp]
theorem cosetMatrixCoefficient_eq_zero_iff : ρ.cosetMatrixCoefficient K l hl = 0 ↔ l = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun w ↦ ?_, fun h ↦ ?_⟩
  · simpa [h] using (ρ.coeff_cosetMatrixCoefficient_apply K l hl w 1).symm
  · ext w x
    induction x using QuotientGroup.induction_on with | H g =>
    simp [h]

end Coset

section Splitting

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module 𝕜 V] {ρ : Representation 𝕜 G V}

/-- Over `ℝ` or `ℂ`, let `i` be an injective intertwining map from `ρ` to a permutation
representation. If the vectors fixed by the compact open subgroup `K` form a finite-dimensional
space, then each linear form fixed by `K` is the pairing with a vector fixed by `K`. -/
private theorem exists_sesqForm_eq [IsSmooth ρ] {X : Type*} [MulAction G X]
    (i : IntertwiningMap ρ (ofMulAction 𝕜 G X)) (hi : Injective i) (K : OpenSubgroup G)
    [CompactSpace K] [FiniteDimensional 𝕜 (invariants (ρ.comp (K : Subgroup G).subtype))]
    {l : Dual 𝕜 V} (hl : (K : Subgroup G) ≤ ρ.dual.stabilizer l) :
    ∃ v, (K : Subgroup G) ≤ ρ.stabilizer v ∧ ∀ w, sesqForm (i v) (i w) = l w := by
  let F := invariants (ρ.comp (K : Subgroup G).subtype)
  let Ψ : F →ₗ⋆[𝕜] Dual 𝕜 F :=
    (LinearMap.lcomp 𝕜 𝕜 (i.toLinearMap ∘ₗ F.subtype)).comp
      (sesqForm.comp (i.toLinearMap ∘ₗ F.subtype))
  have hΨ (u w : F) : Ψ u w = sesqForm (i u) (i w) := rfl
  -- The form is definite, so no nonzero vector is orthogonal to all of `F`.
  have hbot : (LinearMap.range Ψ).dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw ↦ Subtype.ext (hi ?_)
    have h := (Submodule.mem_dualCoannihilator _).1 hw (Ψ w) ⟨w, rfl⟩
    simpa using sesqForm_self_eq_zero.1 ((hΨ w w).symm.trans h)
  have htop : LinearMap.range Ψ = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range Ψ), hbot,
      Submodule.dualAnnihilator_bot]
  obtain ⟨u, hu⟩ := LinearMap.range_eq_top.1 htop (l ∘ₗ F.subtype)
  refine ⟨u, fun k hk ↦ mem_stabilizer.2 (u.property ⟨k, hk⟩), fun w ↦ ?_⟩
  -- Both sides are invariant under `K`, so averaging over `K` reduces to vectors of `F`.
  have hK : TauCeti.HasUnitProOrder 𝕜 K := TauCeti.hasUnitProOrder_of_algebra 𝕜
  have h₁ := map_smoothAverage_of_forall_apply_eq (ρ.comp (K : Subgroup G).subtype) hK
    (sesqForm (i u) ∘ₗ i.toLinearMap) (v := w) fun k ↦ by
      have hk : ρ k u = u := u.property k
      calc
        sesqForm (i u) (i (ρ k w)) = sesqForm (i (ρ k u)) (i (ρ k w)) := by rw [hk]
        _ = sesqForm (i u) (i w) := by simp only [i.isIntertwining, sesqForm_ofMulAction]
  have h₂ := map_smoothAverage_of_forall_apply_eq (ρ.comp (K : Subgroup G).subtype) hK l (v := w)
    fun k ↦ by
      have hk := LinearMap.congr_fun (mem_stabilizer.1 (hl (inv_mem k.property))) w
      rwa [dual_apply, Dual.transpose_apply, inv_inv] at hk
  have hw := smoothAverage_apply_mem_invariants (ρ.comp (K : Subgroup G).subtype) hK w
  exact h₁.symm.trans ((LinearMap.congr_fun hu ⟨_, hw⟩).trans h₂)

/-- **An irreducible compact representation splits off a permutation representation.** Over `ℝ` or
`ℂ`, let `ρ` be irreducible and admissible with compactly supported matrix coefficients, and let
`l ≠ 0` be a linear form fixed by the compact open subgroup `K`. Then there is a vector `v` fixed
by `K` such that `[g K] ↦ ρ g v` is a left inverse of the map given by the matrix coefficients
of `l`. -/
theorem exists_cosetLift_comp_cosetMatrixCoefficient_eq_id [HasCompactMatrixCoefficients ρ]
    [IsAdmissible ρ] [ρ.IsIrreducible] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {l : Dual 𝕜 V} (hl : (K : Subgroup G) ≤ ρ.dual.stabilizer l) (hl0 : l ≠ 0) :
    ∃ (v : V) (hv : (K : Subgroup G) ≤ ρ.stabilizer v),
      (ρ.cosetLift K v hv).comp (ρ.cosetMatrixCoefficient K l hl) = IntertwiningMap.id ρ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have := IsAdmissible.finite_invariants (ρ := ρ) K hK
  let i := ρ.cosetMatrixCoefficient K l hl
  have hi : Injective i := (IsIrreducible.injective_or_eq_zero i).resolve_right
    fun h ↦ hl0 ((ρ.cosetMatrixCoefficient_eq_zero_iff K l hl).1 h)
  obtain ⟨v, hv, hvl⟩ := exists_sesqForm_eq i hi K hl
  refine ⟨v, hv, IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)⟩
  -- The left inverse is adjoint to `i`.
  have hadj (w' : V) (f : 𝕜[G ⧸ (K : Subgroup G)]) :
      sesqForm (i w') (i (ρ.cosetLift K v hv f)) = sesqForm (i w') f := by
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single x r =>
      induction x using QuotientGroup.induction_on with | H g =>
      have h : sesqForm (i (ρ g v)) (i w') = l (ρ g⁻¹ w') := by
        have h := sesqForm_ofMulAction g (i v) (i (ρ g⁻¹ w'))
        rwa [← i.isIntertwining, ← i.isIntertwining, self_inv_apply, hvl] at h
      rw [cosetLift_single, map_smul, map_smul, ← star_sesqForm, h,
        sesqForm_single_right, coeff_cosetMatrixCoefficient_apply, smul_eq_mul]
  have h0 : i (ρ.cosetLift K v hv (i w) - w) = 0 := sesqForm_self_eq_zero.1 <| by
    rw [map_sub, map_sub, sub_eq_zero, ← map_sub i]
    exact hadj _ (i w)
  exact sub_eq_zero.1 (hi (h0.trans (map_zero i).symm))

end Splitting

end Representation

open CategoryTheory Opposite Representation

universe u v

namespace TauCeti.SmoothRep

variable {𝕜 : Type u} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- **An irreducible compact representation over `ℝ` or `ℂ` is projective** in the category of
smooth representations, if the compact open subgroups of `G` form a neighbourhood basis of `1`. -/
theorem projective_of_hasCompactMatrixCoefficients (hG : HasCofinalUnitProOrder 𝕜 G)
    (W : SmoothRep.{max u v} 𝕜 G) [HasCompactMatrixCoefficients W.obj.ρ]
    [W.obj.ρ.IsIrreducible] : CategoryTheory.Projective W := by
  have := HasCompactMatrixCoefficients.isAdmissible_of_isIrreducible (ρ := W.obj.ρ) hG
  -- The smooth dual is irreducible, so it contains a nonzero linear form.
  have := (IsIrreducible.smoothDual (ρ := W.obj.ρ) ‹_› hG).nontrivial
  obtain ⟨⟨l, hls⟩, hl0⟩ := exists_ne (0 : W.obj.ρ.dual.smoothVectors.toSubmodule)
  obtain ⟨U, hU⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 hls
  obtain ⟨K, hK, hKu, hKU⟩ := hG.exists_le U
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKl : (K : Subgroup G) ≤ W.obj.ρ.dual.stabilizer l := fun _ hx ↦ hU (hKU hx)
  obtain ⟨v, hv, h⟩ := exists_cosetLift_comp_cosetMatrixCoefficient_eq_id K hK
    hKl fun h ↦ hl0 (Subtype.ext h)
  have := projective_ofMulAction_quotient (A := 𝕜) K hKu
  let r : Retract W (SmoothRep.of (ofMulAction 𝕜 G (G ⧸ (K : Subgroup G)))) :=
    { i := ObjectProperty.homMk (Rep.ofHom (W.obj.ρ.cosetMatrixCoefficient K l hKl))
      r := ObjectProperty.homMk (Rep.ofHom (W.obj.ρ.cosetLift K v hv))
      retract := ObjectProperty.hom_ext _ (Rep.hom_ext h) }
  exact r.projective

private theorem projective_smoothDualObj (hG : HasCofinalUnitProOrder 𝕜 G)
    (W : SmoothRep.{max u v} 𝕜 G) [HasCompactMatrixCoefficients W.obj.ρ]
    [W.obj.ρ.IsIrreducible] : CategoryTheory.Projective (smoothDualObj.{v} W) := by
  have hW : IsAdmissible W.obj.ρ :=
    HasCompactMatrixCoefficients.isAdmissible_of_isIrreducible (ρ := W.obj.ρ) hG
  have : HasCompactMatrixCoefficients (smoothDualObj.{v} W).obj.ρ :=
    HasCompactMatrixCoefficients.smoothDual (ρ := W.obj.ρ) hG
  have : (smoothDualObj.{v} W).obj.ρ.IsIrreducible :=
    IsIrreducible.smoothDual (ρ := W.obj.ρ) ‹_› hG
  exact projective_of_hasCompactMatrixCoefficients hG (smoothDualObj.{v} W)

/-- **An irreducible compact representation over `ℝ` or `ℂ` is injective** in the category of
smooth representations, if the compact open subgroups of `G` form a neighbourhood basis of `1`. -/
theorem injective_of_hasCompactMatrixCoefficients (hG : HasCofinalUnitProOrder 𝕜 G)
    (W : SmoothRep.{max u v} 𝕜 G) [HasCompactMatrixCoefficients W.obj.ρ]
    [W.obj.ρ.IsIrreducible] : CategoryTheory.Injective W := by
  have := HasCompactMatrixCoefficients.isAdmissible_of_isIrreducible (ρ := W.obj.ρ) hG
  have := projective_smoothDualObj hG W
  -- `W` is admissible, so it is isomorphic to its smooth bidual.
  exact .of_iso (smoothBidualIso.{v} hG W).symm (injective_smoothDualObj hG (smoothDualObj.{v} W))

end TauCeti.SmoothRep
