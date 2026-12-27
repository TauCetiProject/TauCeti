/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Basic
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Adjoint
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Sl2

/-!
# The `sl₂` triple of a pure Weil–Deligne parameter

Let `(φ, N)` be a pure Weil–Deligne parameter with values in an affine group `G` over a field `E` of
characteristic zero, whose cotangent space at the identity is finite-dimensional, and let `Φ` be a
geometric Frobenius lift. If `N ≠ 0`, then `N` is the lowering element of an `sl₂` triple
`(h, e, N)` in `Lie(G)` whose neutral element `h` is fixed by `Ad(φ(Φ))`
(`TauCeti.GroupWeilDeligneParameter.IsPure.exists_isSl2Triple`). No reductivity is needed: purity of
the composite with the adjoint representation says that the weights of `φ(Φ)` give a monodromy
grading of `ad N`, and a grading of this kind determines the triple. This last step does not need
weights: it holds for every monodromy grading of `ad N` in which `N` has degree `-2`
(`TauCeti.GroupWeilDeligneParameter.exists_isSl2Triple_of_isMonodromyGrading`).

If `G` is of finite type, such a triple has a cocharacter `μ`. With it, purity of the parameter at
`Φ`, a condition on the pair `(φ(Φ), N)`, becomes a condition of weight `0` on the single point
`φ(Φ) ^ 2 μ(q)⁻¹` of `G` (`IsSl2Triple.isGradedPure_basePointsRepresentation_iff`).

## Main results

* `TauCeti.GroupWeilDeligneParameter.exists_isSl2Triple_of_isMonodromyGrading`: the `sl₂` triple of
  a monodromy grading of `ad N`.
* `TauCeti.GroupWeilDeligneParameter.IsPure.exists_isSl2Triple`: the `sl₂` triple of a pure
  parameter.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.6.
-/

public section

open Module TauCeti WithConv

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Derivation.adjointComodule

namespace TauCeti.GroupWeilDeligneParameter

universe u

variable {E H : Type u} {W : Type*} [Field E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [CommRing H] [HopfAlgebra E H]
  [Module.Finite E (Bialgebra.CotangentSpace E H)] {deg : W →* Multiplicative ℤ} {q : ℕ}
  {D : GroupWeilDeligneParameter E W H deg q}

/-- **The `sl₂` triple of a monodromy grading.** Let `(φ, N)` be a parameter with `N ≠ 0`, and let
`G` be a monodromy grading of `ad N` centred at `0` in which `N` has degree `-2`. Then `N` is the
lowering element of an `sl₂` triple `(h, e, N)` in the Lie algebra of the group such that
`Ad(φ(w)) h = h` for every `w` that preserves `G 2`. -/
theorem exists_isSl2Triple_of_isMonodromyGrading [CharZero E]
    {G : ℤ → Submodule E (Module.Dual E (Bialgebra.CotangentSpace E H))}
    (hG : D.adjointComp.N.IsMonodromyGrading 0 G)
    (hN2 : Derivation.cotangentDualLieEquiv.symm D.N ∈ G (-2)) (hN : D.N ≠ 0) :
    ∃ h e, IsSl2Triple h e D.N ∧ ∀ w, G 2 ≤ (G 2).comap (D.adjointComp.r w) →
      Derivation.adDerivation E
        ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (D.φ w)) h = h := by
  let T := Derivation.cotangentDualLieEquiv (R := E) (H := H)
  have hadN : D.adjointComp.N = LieAlgebra.ad E _ (T.symm D.N) :=
    LinearMap.ext fun x ↦ by rw [adjointComp_N_apply, LieAlgebra.ad_apply]
  rw [hadN] at hG
  have hn : T.symm D.N ≠ 0 := fun h0 ↦ hN (by rw [← T.apply_symm_apply D.N, h0, map_zero])
  obtain ⟨h, e, t, hh⟩ := exists_isSl2Triple_of_isMonodromyGrading_ad hG hN2 hn
  refine ⟨T h, T e, by simpa using t.mapLieEquiv T, fun w hw ↦ ?_⟩
  have hσ (x) : Derivation.basePointsAdjointLieEquiv (D.φ w) x = D.adjointComp.r w x := by
    rw [Derivation.basePointsAdjointLieEquiv_apply, adjointComp_r_apply]
  have hNw := D.adjointComp_r_apply_symm_N w
  have hq : (q : E) ^ (deg w).toAdd ≠ 0 := fun h0 ↦
    hn ((Representation.apply_bijective _ w).injective (by rw [hNw, h0, zero_smul, map_zero]))
  have hfix : D.adjointComp.r w h = h := (hσ h).symm.trans <|
    hh (Derivation.basePointsAdjointLieEquiv (D.φ w)).toLieHom _ hq ((hσ _).trans hNw)
      fun x hx ↦ (hσ x).symm ▸ hw hx
  have hT := Derivation.basePointsRepresentation_cotangentDualLieEquiv_symm (D.φ w) (T h)
  rw [T.symm_apply_apply, ← adjointComp_r_apply, hfix] at hT
  exact ((congrArg T hT).trans (T.apply_symm_apply _)).symm

/-- **The `sl₂` triple of a pure parameter.** Let `(φ, N)` be a pure parameter with values in an
affine group with finite-dimensional cotangent space, for instance of finite type. Let `N ≠ 0` and
let `Φ` be a geometric Frobenius lift. Then `N` is the lowering element of an `sl₂` triple
`(h, e, N)` in the Lie algebra of the group such that `Ad(φ(Φ)) h = h`. -/
theorem IsPure.exists_isSl2Triple [Algebra ℚ E] {Φ : W} (hD : D.IsPure) (hN : D.N ≠ 0)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    ∃ h e, IsSl2Triple h e D.N ∧ Derivation.adDerivation E
      ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (D.φ Φ)) h = h := by
  have : CharZero E := algebraRat.charZero E
  have hq := hD.one_lt hΦ
  have hα := isWeilNumber_ratCast_zpow (K := E) (q := (q : ℚ)) (by exact_mod_cast hq) (-1)
  rw [Rat.cast_natCast, Rat.cast_natCast] at hα
  obtain ⟨h, e, t, hh⟩ := exists_isSl2Triple_of_isMonodromyGrading
    (hD.isPure_adjointComp.isMonodromyGrading hΦ)
    (mem_weightPart_of_apply_eq_smul hα (by rw [D.adjointComp_r_apply_symm_N, hΦ, toAdd_ofAdd])) hN
  exact ⟨h, e, t, hh Φ weightPart_le_comap⟩

end TauCeti.GroupWeilDeligneParameter
