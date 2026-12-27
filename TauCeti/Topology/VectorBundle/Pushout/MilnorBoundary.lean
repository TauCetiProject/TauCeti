/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.CommRing
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Naturality
public import TauCeti.Topology.VectorBundle.ContinuousSection.Pullback
public import TauCeti.Topology.VectorBundle.Pushout.Section

/-!
# The Milnor boundary of a clutching function is the class of the clutched bundle

Let `i : S ⟶ X` and `j : S ⟶ Y` be maps of compact Hausdorff spaces with pushout
`M = pushout i j`, such that one of the restrictions `C(X, 𝕜) → C(S, 𝕜)`, `C(Y, 𝕜) → C(S, 𝕜)` is
surjective. The rings of functions form a Milnor square with fibre product `D ≃ C(M, 𝕜)`, whose
boundary `δ : K₁(C(S, 𝕜)) → K₀(D)` is `RingHom.milnorBoundary`. For a bundle `E` of rank `n` over
`M` clutched along `u ∈ GLₙ(C(S, 𝕜))`, this file identifies `δ [u]`, transported to
`K₀(C(M, 𝕜))`, with `[Γ(E)] - n [C(M, 𝕜)]`, where `Γ(E)` is the module of continuous sections of
`E` (`TauCeti.ClutchingFrames.map_milnorBoundary_mk`).

The same holds on any space `M` with a homeomorphism `pushout i j ≃ₜ M`, for a bundle on `M` whose
pullback to `pushout i j` is clutched along `u`
(`TauCeti.ClutchingFrames.map_milnorBoundary_mk_of_homeomorph`).

Here `[Γ(E)]` is a class in the algebraic `K₀` of the ring `C(M, 𝕜)`; no comparison with the
topological K-theory of `M` is made.

## Main results

* `TauCeti.ClutchingFrames.map_milnorBoundary_mk`: `δ [u] = [Γ(E)] - n [C(M, 𝕜)]`.
* `TauCeti.ClutchingFrames.finite_continuousSection_of_homeomorph`,
  `TauCeti.ClutchingFrames.projective_continuousSection_of_homeomorph` and
  `TauCeti.ClutchingFrames.map_milnorBoundary_mk_of_homeomorph`: the module of sections and its
  class for a bundle on a space homeomorphic to the pushout.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, Clutching Construction 4.7,
  and Chapter II, §2, the Mayer–Vietoris paragraph before Theorem 2.9.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §§2–3.
-/

public section

noncomputable section

open Bundle CategoryTheory CompHaus Limits Matrix

namespace TauCeti.ClutchingFrames

universe v₁ v₂

variable {X Y S : CompHaus.{v₁}} {i : S ⟶ X} {j : S ⟶ Y}
  {𝕜 : Type v₂} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {k : ℕ} {u : GL (Fin k) C(S, 𝕜)}
  {E : ↥(pushout i j) → Type v₂} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [TopologicalSpace (TotalSpace (Fin k → 𝕜) E)] [FiberBundle (Fin k → 𝕜) E]
  [VectorBundle 𝕜 (Fin k → 𝕜) E]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- **The Milnor boundary of a clutching function.** If restriction to `S` is surjective on one of
the two legs, the boundary `δ [u]` of the class of `u ∈ GLₙ(C(S, 𝕜))` in `K₁(C(S, 𝕜))`, read in
`K₀` of the ring of functions on `pushout i j`, is `[Γ(E)] - n [C(pushout i j, 𝕜)]` for the module
`Γ(E)` of continuous sections of any bundle `E` clutched along `u`. -/
theorem map_milnorBoundary_mk (a : ClutchingFrames i j u E)
    (h : Function.Surjective (compRightRingHom 𝕜 i) ∨ Function.Surjective (compRightRingHom 𝕜 j)) :
    letI := a.finite_continuousSection h
    letI := a.projective_continuousSection h
    KZero.map ((continuousMapPushoutRingEquiv i j 𝕜).symm : _ →+* C(↥(pushout i j), 𝕜))
        (RingHom.milnorBoundary _ _ h (.ofMul (AlgebraicK1.mk C(S, 𝕜) k u))) =
      (KZero.splitK0Equiv C(↥(pushout i j), 𝕜)).symm
        (FiniteProjectiveModules.classOf C(↥(pushout i j), 𝕜)
          (ContinuousSection 𝕜 (Fin k → 𝕜) E) k) := by
  have := a.finite_continuousSection h
  have := a.projective_continuousSection h
  rw [KZero.splitK0Equiv_symm_classOf, RingHom.milnorBoundary_mk, map_sub, map_nsmul,
    KZero.map_of_finiteProjectiveModulesRegular]
  congr 1
  apply KZero.map_of_linearEquiv
  rw [RingHom.patchedFiniteProjective_obj, KZero.finiteProjectiveRightEquivalence_functor_obj_obj]
  -- `e` identifies the scalars of right modules. The sections are a right module by restriction of
  -- scalars along `o : Rᵐᵒᵖ ≃+* R`, for `R` the ring of functions on the pushout.
  let e := (continuousMapPushoutRingEquiv i j 𝕜).symm.op
  let o := (RingEquiv.toOpposite C(↥(pushout i j), 𝕜)).symm
  have : RingHomCompTriple
      (RingHomClass.toRingHom (continuousMapPushoutOpRingEquiv i j 𝕜).symm)
      (RingHomClass.toRingHom o.symm) (RingHomClass.toRingHom e) := ⟨by ext; simp [e, o]⟩
  have : RingHomCompTriple (RingHomClass.toRingHom o)
      (RingHomClass.toRingHom (continuousMapPushoutOpRingEquiv i j 𝕜))
      (RingHomClass.toRingHom e.symm) := ⟨by ext; simp [e, o]⟩
  have he : RingHom.op (RingHomClass.toRingHom (continuousMapPushoutRingEquiv i j 𝕜).symm) =
      RingHomClass.toRingHom e := by ext; simp [e]
  rw [he]
  exact BalancedExtension.equivOfSemilinearEquiv <| a.sectionsEquiv.symm.trans
    (o.restrictScalarsSemilinearEquiv (.of _ (ContinuousSection 𝕜 (Fin k → 𝕜) E))).symm

section Homeomorph

variable {M : Type v₁} [TopologicalSpace M] {F : M → Type v₂} [∀ m, NormedAddCommGroup (F m)]
  [∀ m, NormedSpace 𝕜 (F m)] [TopologicalSpace (TotalSpace (Fin k → 𝕜) F)]
  [FiberBundle (Fin k → 𝕜) F] [VectorBundle 𝕜 (Fin k → 𝕜) F]
  {e : (pushout i j : CompHaus) ≃ₜ M}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The continuous sections of a bundle on `M ≃ₜ pushout i j` form a finitely generated module over
the continuous functions, if the pullback of the bundle to `pushout i j` is clutched and restriction
to `S` is surjective on one of the two legs. -/
theorem finite_continuousSection_of_homeomorph (a : ClutchingFrames i j u (e.toContinuousMap *ᵖ F))
    (h : Function.Surjective (compRightRingHom 𝕜 i) ∨ Function.Surjective (compRightRingHom 𝕜 j)) :
    Module.Finite C(M, 𝕜) (ContinuousSection 𝕜 (Fin k → 𝕜) F) :=
  have := a.finite_continuousSection h
  .of_surjective (ContinuousSection.pullbackEquiv e).symm.toLinearMap
    (ContinuousSection.pullbackEquiv e).symm.surjective

/-- The continuous sections of a bundle on `M ≃ₜ pushout i j` form a projective module over the
continuous functions, if the pullback of the bundle to `pushout i j` is clutched and restriction to
`S` is surjective on one of the two legs. -/
theorem projective_continuousSection_of_homeomorph
    (a : ClutchingFrames i j u (e.toContinuousMap *ᵖ F))
    (h : Function.Surjective (compRightRingHom 𝕜 i) ∨ Function.Surjective (compRightRingHom 𝕜 j)) :
    Module.Projective C(M, 𝕜) (ContinuousSection 𝕜 (Fin k → 𝕜) F) :=
  have := a.projective_continuousSection h
  .of_equiv (ContinuousSection.pullbackEquiv e).symm

/-- **The Milnor boundary of a clutching function**, for a bundle `F` on a space `M` homeomorphic to
`pushout i j`: if the pullback of `F` to `pushout i j` is clutched along `u ∈ GLₙ(C(S, 𝕜))`, then
`δ [u]`, read in `K₀(C(M, 𝕜))`, is `[Γ(F)] - n [C(M, 𝕜)]`. -/
theorem map_milnorBoundary_mk_of_homeomorph
    (a : ClutchingFrames i j u (e.toContinuousMap *ᵖ F))
    (h : Function.Surjective (compRightRingHom 𝕜 i) ∨ Function.Surjective (compRightRingHom 𝕜 j)) :
    letI := a.finite_continuousSection_of_homeomorph h
    letI := a.projective_continuousSection_of_homeomorph h
    KZero.map (pullbackRingEquivOfHomeomorph 𝕜 e : _ →+* C(M, 𝕜))
        (RingHom.milnorBoundary _ _ h (.ofMul (AlgebraicK1.mk C(S, 𝕜) k u))) =
      (KZero.splitK0Equiv C(M, 𝕜)).symm
        (FiniteProjectiveModules.classOf C(M, 𝕜) (ContinuousSection 𝕜 (Fin k → 𝕜) F) k) := by
  have := a.finite_continuousSection h
  have := a.projective_continuousSection h
  have := a.finite_continuousSection_of_homeomorph h
  have := a.projective_continuousSection_of_homeomorph h
  let r := (e.compRightAlgEquiv 𝕜 𝕜).toRingEquiv.symm
  have hr : (pullbackRingEquivOfHomeomorph 𝕜 e : _ →+* C(M, 𝕜)) =
      (r : C(↥(pushout i j), 𝕜) →+* C(M, 𝕜)).comp
        ((continuousMapPushoutRingEquiv i j 𝕜).symm : ↥((compRightRingHom 𝕜 i).pullback
          (compRightRingHom 𝕜 j)) →+* C(↥(pushout i j), 𝕜)) := by
    ext p m
    obtain ⟨m, rfl⟩ := e.surjective m
    simp [r]
  rw [hr, ← KZero.map_map, a.map_milnorBoundary_mk h, KZero.map_splitK0Equiv_symm,
    FiniteProjectiveModules.map_extendScalars_classOf]
  congr 1
  exact FiniteProjectiveModules.classOf_congr
    (BalancedExtension.equivOfSemilinearEquiv (ContinuousSection.pullbackEquiv e).symm) k

end Homeomorph

end TauCeti.ClutchingFrames
