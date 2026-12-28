/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dimension.Pi
public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Cocycle

/-!
# Coherent orientations of the normal obstruction directions

Let `𝒜` be an implicit atlas with obstruction spaces `E_I = ∏_(α ∈ I) E_α`. The orientation line
of the virtual orientation sheaf `o_X` read in the chart `I` is `o_x(X_I) ⊗ o(E_I)^∨` (Pardon,
Definition 4.1.3). The action of `Γ_I` on these lines records the factor `o(E_I)^∨` by the sign of
the determinant by which `Γ_I` acts on `E_I` (`TauCeti.ImplicitAtlas.orientationTransport`): it
reads the line relative to an orientation `ω_I` of `E_I`. In these terms the comparison of the
lines of the charts `I ⊆ J` is the coordinate change `c ↦ o_IJ × c`
(`TauCeti.ImplicitAtlas.localHomologyCoordinateChange`), where `o_IJ` is the orientation of the
normal directions `E_(J ∖ I)` with `o_IJ × ω_I = ω_J` under `E_J = E_(J ∖ I) × E_I`. This file
constructs these normal orientations and proves that they form a cocycle.

* **Normal orientations.** For a family `ω` of orientations of the spaces `E_I`, written as
  `E_(I ∖ ∅)` so that the product of normal classes `TauCeti.localHomologySdiffCross` applies to
  them, and for `I ⊆ J`, `TauCeti.normalOrientation ω hIJ` is the orientation `o_IJ` of
  `E_(J ∖ I)` with `o_IJ × ω_I = ω_J`
  (`TauCeti.eqToHom_localHomologySdiffCross_normalOrientation`); it is the only class of
  `E_(J ∖ I)` with this property (`TauCeti.eq_normalOrientation_iff`).
* **Cocycle.** For `I ⊆ J ⊆ K`, `o_IK = o_JK × o_IJ` (`TauCeti.normalOrientation_trans`), by the
  associativity of the product of normal classes (`TauCeti.localHomologySdiffCross_assoc`).
* **Coordinate changes.** Hence the coordinate changes along the normal orientations satisfy the
  cocycle condition on the nose: changing coordinates from `X_I` to `X_J` along `o_IJ` and then
  from `X_J` to `X_K` along `o_JK` is changing coordinates from `X_I` to `X_K` along `o_IK`
  (`TauCeti.ImplicitAtlas.localHomologyCoordinateChange_normalOrientation_comp`). For arbitrary
  normal classes the composite is the coordinate change along their product
  (`TauCeti.ImplicitAtlas.localHomologyCoordinateChange_comp`).

These coordinate changes are the transition maps from which `o_X` is glued; the sheaf itself is not
constructed here.

The degrees `dim E_(K ∖ J) + dim E_(J ∖ I)` and `dim E_(K ∖ I)` are equal
(`Module.finrank_pi_sdiff_add_finrank_pi_sdiff`) but not definitionally so; the statements compare
them by `eqToHom`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.1.1 (orientation
  lines) and Definition 4.1.3 (the virtual orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Set Module

namespace TauCeti

section NormalOrientation

variable {A : Type} [DecidableEq A] {E : A → Type} [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)] [∀ α, FiniteDimensional ℝ (E α)] {I J K : Finset A}

variable (ω : ∀ I : Finset A,
  LocalOrientation ((α : ↥(I \ ∅)) → E α) 0 (finrank ℝ ((α : ↥(I \ ∅)) → E α)))

/-- For orientations `ω_I` of the obstruction spaces and `I ⊆ J`, some orientation `o` of the
normal directions `E_(J ∖ I)` satisfies `o × ω_I = ω_J`. -/
theorem exists_eqToHom_localHomologySdiffCross_eq (hIJ : I ⊆ J) :
    ∃ o : LocalOrientation ((α : ↥(J \ I)) → E α) 0 (finrank ℝ ((α : ↥(J \ I)) → E α)),
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) _)
          (Module.finrank_pi_sdiff_add_finrank_pi_sdiff (Finset.empty_subset I) hIJ))
        (localHomologySdiffCross (Finset.empty_subset I) hIJ o.val (ω I).val) = (ω J).val := by
  set e := congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
    ({0} : Set ((α : ↥(J \ ∅)) → E α)))
    (Module.finrank_pi_sdiff_add_finrank_pi_sdiff (R := ℝ) (M := E) (Finset.empty_subset I) hIJ)
  -- Cross an arbitrary orientation `o₀` of `E_(J ∖ I)` with `ω_I`, and correct its sign.
  let o₀ : LocalOrientation ((α : ↥(J \ I)) → E α) 0 (finrank ℝ ((α : ↥(J \ I)) → E α)) :=
    ⟨(singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ))
      (OpenPartialHomeomorph.refl ((α : ↥(J \ I)) → E α)) (mem_univ 0)).inv 1,
      isLocalOrientation_inv_one _⟩
  have hP : IsLocalOrientation 0 _ (eqToHom e
      (localHomologySdiffCross (Finset.empty_subset I) hIJ o₀.val (ω I).val)) :=
    (o₀.property.localHomologySdiffCross _ _ rfl (ω I).property).map (eqToIso e)
  rcases (ω J).property.eq_or_eq_neg
    (singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ))
      (OpenPartialHomeomorph.refl ((α : ↥(J \ ∅)) → E α)) (mem_univ 0)) hP with h | h
  · exact ⟨o₀, h⟩
  · refine ⟨-o₀, ?_⟩
    rw [LocalOrientation.coe_neg, localHomologySdiffCross_neg_left, map_neg, h, neg_neg]

/-- **The normal orientation** `o_IJ` of `E_(J ∖ I)`, for orientations `ω` of the obstruction
spaces and `I ⊆ J`: the orientation with `o_IJ × ω_I = ω_J` under `E_J = E_(J ∖ I) × E_I`
(`TauCeti.eqToHom_localHomologySdiffCross_normalOrientation`). -/
def normalOrientation (hIJ : I ⊆ J) :
    LocalOrientation ((α : ↥(J \ I)) → E α) 0 (finrank ℝ ((α : ↥(J \ I)) → E α)) :=
  (exists_eqToHom_localHomologySdiffCross_eq ω hIJ).choose

/-- **The normal orientation is the quotient of the orientations**: `o_IJ × ω_I = ω_J`. -/
theorem eqToHom_localHomologySdiffCross_normalOrientation (hIJ : I ⊆ J) :
    eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) _)
        (Module.finrank_pi_sdiff_add_finrank_pi_sdiff (Finset.empty_subset I) hIJ))
      (localHomologySdiffCross (Finset.empty_subset I) hIJ (normalOrientation ω hIJ).val
        (ω I).val) = (ω J).val :=
  (exists_eqToHom_localHomologySdiffCross_eq ω hIJ).choose_spec

/-- **Uniqueness of the normal orientation.** A class `o` of `E_(J ∖ I)` in the top degree is the
normal orientation `o_IJ` exactly when `o × ω_I = ω_J`. -/
theorem eq_normalOrientation_iff (hIJ : I ⊆ J)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) (finrank ℝ ((α : ↥(J \ I)) → E α))) :
    o = (normalOrientation ω hIJ).val ↔
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) _)
          (Module.finrank_pi_sdiff_add_finrank_pi_sdiff (Finset.empty_subset I) hIJ))
        (localHomologySdiffCross (Finset.empty_subset I) hIJ o (ω I).val) = (ω J).val := by
  refine ⟨fun h ↦ h ▸ eqToHom_localHomologySdiffCross_normalOrientation ω hIJ, fun h ↦ ?_⟩
  -- `o` is a multiple `c • o_IJ`, and then `c • ω_J = ω_J`, so `c = 1`.
  obtain ⟨c, rfl⟩ := (isLocalOrientation_iff _ _ _).1 (normalOrientation ω hIJ).property o
  have hc : (c - 1) • (ω J).val = 0 := by
    rw [sub_zsmul, one_zsmul, add_neg_eq_zero]
    nth_rw 2 [← h]
    rw [← eqToHom_localHomologySdiffCross_normalOrientation ω hIJ,
      localHomologySdiffCross_zsmul_left, map_zsmul]
  rw [sub_eq_zero.1 (((ω J).property.zsmul_eq_zero_iff
    (singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ))
      (OpenPartialHomeomorph.refl ((α : ↥(J \ ∅)) → E α)) (mem_univ 0))).1 hc), one_zsmul]

/-- **The normal orientations form a cocycle.** For `I ⊆ J ⊆ K`, `o_IK = o_JK × o_IJ` under
`E_(K ∖ I) = E_(K ∖ J) × E_(J ∖ I)`. -/
theorem normalOrientation_trans (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    (normalOrientation ω (hIJ.trans hJK)).val =
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) _)
          (Module.finrank_pi_sdiff_add_finrank_pi_sdiff hIJ hJK))
        (localHomologySdiffCross hIJ hJK (normalOrientation ω hJK).val
          (normalOrientation ω hIJ).val) := by
  symm
  rw [eq_normalOrientation_iff,
    localHomologySdiffCross_eqToHom_left _ _
      (Module.finrank_pi_sdiff_add_finrank_pi_sdiff hIJ hJK),
    ← ConcreteCategory.comp_apply, eqToHom_trans]
  -- Reassociate `(o_JK × o_IJ) × ω_I` to `o_JK × (o_IJ × ω_I)`, and use `o_IJ × ω_I = ω_J` and
  -- `o_JK × ω_J = ω_K`.
  have hZ : localHomologySdiffCross (Finset.empty_subset I) hIJ (normalOrientation ω hIJ).val
      (ω I).val = eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) _)
        (Module.finrank_pi_sdiff_add_finrank_pi_sdiff (Finset.empty_subset I) hIJ)).symm
        (ω J).val := by
    rw [← eqToHom_localHomologySdiffCross_normalOrientation ω hIJ, ← ConcreteCategory.comp_apply,
      eqToHom_trans, eqToHom_refl, ConcreteCategory.id_apply]
  -- Transport along `dim E_(K ∖ J) + (dim E_(J ∖ I) + dim E_(I ∖ ∅)) = dim E_(K ∖ ∅)` through the
  -- associativity of the degrees.
  have htrans {X Y Z : ModuleCat.{0} ℤ} (p : X = Z) (q : X = Y) (x : X) :
      eqToHom p x = eqToHom (q.symm.trans p) (eqToHom q x) := by
    subst q p
    rfl
  rw [htrans _ (congrArg _ (Nat.add_assoc _ _ _)),
    ← localHomologySdiffCross_assoc, hZ, localHomologySdiffCross_eqToHom_right _ _
      (Module.finrank_pi_sdiff_add_finrank_pi_sdiff (Finset.empty_subset I) hIJ).symm,
    ← ConcreteCategory.comp_apply, eqToHom_trans]
  exact eqToHom_localHomologySdiffCross_normalOrientation ω hJK

end NormalOrientation

namespace ImplicitAtlas

variable {A : Type} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d)
  (ω : ∀ I : Finset A,
    LocalOrientation ((α : ↥(I \ ∅)) → E α) 0 (finrank ℝ ((α : ↥(I \ ∅)) → E α)))

/-- **The coordinate changes along the normal orientations form a cocycle.** For `I ⊆ J ⊆ K` and
`x ∈ Z_IK` over the regular locus of `X_I`, changing coordinates from `X_I` to `X_J` at `ψ_JK x`
along `o_IJ` and then from `X_J` to `X_K` at `x` along `o_JK` is changing coordinates from `X_I`
to `X_K` at `x` along `o_IK`. The base points `ψ_IJ (ψ_JK x)` and `ψ_IK x`, and the degrees, are
compared by `eqToHom`. -/
@[reassoc]
theorem localHomologyCoordinateChange_normalOrientation_comp {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) (x : kuranishiZeroSet 𝒜.kuranishi J K)
    (hxI : x.val ∈ kuranishiZeroSet 𝒜.kuranishi I K)
    (hx : 𝒜.footprintMap (hIJ.trans hJK) ⟨x, hxI⟩ ∈ 𝒜.regLocus I) (k : ℕ)
    (hy : 𝒜.footprintMap hIJ ⟨𝒜.footprintMap hJK x,
        (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem hJK x).1 hxI⟩ ∈ 𝒜.regLocus I :=
      (𝒜.footprintMap_footprintMap_mk hIJ hJK x hxI).symm ▸ hx)
    (hxJ : 𝒜.footprintMap hJK x ∈ 𝒜.regLocus J :=
      𝒜.mem_regLocus_of_footprintMap_mem hIJ _ hy) :
    𝒜.localHomologyCoordinateChange hIJ ⟨𝒜.footprintMap hJK x,
          (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem hJK x).1 hxI⟩ hy
          (normalOrientation ω hIJ).val k ≫
        𝒜.localHomologyCoordinateChange hJK x hxJ (normalOrientation ω hJK).val
          (finrank ℝ ((α : ↥(J \ I)) → E α) + k) =
      eqToHom (by rw [𝒜.footprintMap_footprintMap_mk hIJ hJK x hxI]) ≫
        𝒜.localHomologyCoordinateChange (hIJ.trans hJK) ⟨x, hxI⟩ hx
          (normalOrientation ω (hIJ.trans hJK)).val k ≫
        eqToHom (by
          rw [← Module.finrank_pi_sdiff_add_finrank_pi_sdiff hIJ hJK, Nat.add_assoc]) := by
  rw [𝒜.localHomologyCoordinateChange_comp hIJ hJK x hxI hx, normalOrientation_trans ω hIJ hJK,
    localHomologyCoordinateChange_eqToHom _ _ _ _
      (Module.finrank_pi_sdiff_add_finrank_pi_sdiff hIJ hJK),
    Category.assoc, eqToHom_trans]

end ImplicitAtlas

end TauCeti
