/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Pure
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Sl2

/-!
# The `sl₂` triple of a pure Weil–Deligne parameter

Let `(φ, N)` be a pure Weil–Deligne parameter with values in an affine group `G` over a field `E` of
characteristic zero, whose cotangent space at the identity is finite-dimensional, and let `Φ` be a
geometric Frobenius lift. If `N ≠ 0`, then `N` is the lowering element of an `sl₂` triple
`(h, e, N)` in `Lie(G)` whose neutral element `h` is fixed by `Ad(φ(Φ))`
(`TauCeti.GroupWeilDeligneParameter.IsPure.exists_isSl2Triple`). No reductivity is needed: purity of
the composite with the adjoint representation says that the weights of `φ(Φ)` give a monodromy
grading of `ad N`, and a grading of this kind determines the triple.

If `G` is of finite type, such a triple has a cocharacter `μ`. With it, purity of the parameter at
`Φ`, a condition on the pair `(φ(Φ), N)`, becomes a condition of weight `0` on the single point
`φ(Φ) ^ 2 μ(q)⁻¹` of `G` (`IsSl2Triple.isGradedPure_basePointsRepresentation_iff`).

## Main results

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

namespace TauCeti.GroupWeilDeligneParameter

universe u

variable {E H : Type u} {W : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [CommRing H] [HopfAlgebra E H] {deg : W →* Multiplicative ℤ} {q : ℕ}
  {D : GroupWeilDeligneParameter E W H deg q} {Φ : W}

/-- **The `sl₂` triple of a pure parameter.** Let `(φ, N)` be a pure parameter with values in an
affine group with finite-dimensional cotangent space, for instance of finite type. Let `N ≠ 0` and
let `Φ` be a geometric Frobenius lift. Then `N` is the lowering element of an `sl₂` triple
`(h, e, N)` in the Lie algebra of the group such that `Ad(φ(Φ)) h = h`. -/
theorem IsPure.exists_isSl2Triple [Module.Finite E (Bialgebra.CotangentSpace E H)]
    (hD : D.IsPure) (hN : D.N ≠ 0) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    ∃ h e, IsSl2Triple h e D.N ∧ Derivation.adDerivation E
      ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (D.φ Φ)) h = h := by
  have : CharZero E := algebraRat.charZero E
  have hq := hD.one_lt hΦ
  let _ := Derivation.adjointComodule (R := E) (H := H)
  let T := Derivation.cotangentDualLieEquiv (R := E) (H := H)
  obtain ⟨n, hn⟩ : ∃ n, T n = D.N := ⟨T.symm D.N, T.apply_symm_apply _⟩
  have hn0 : n ≠ 0 := by rintro rfl; exact hN (by rw [← hn, map_zero])
  -- The composite with the adjoint representation is pure, with monodromy `ad N`.
  have hgr := (hD.isPure_algebraicComp
    (Module.Dual E (Bialgebra.CotangentSpace E H))).isMonodromyGrading hΦ
  have hadN : (D.algebraicComp (Module.Dual E (Bialgebra.CotangentSpace E H))).N =
      LieAlgebra.ad E _ n := by
    ext1 y
    rw [algebraicComp_N, Derivation.differential_adjointComodule, ← hn, LieAlgebra.ad_apply]
    simp [T]
  -- The Frobenius lift acts by the automorphism `σ = Ad(φ(Φ))`, and `σ n = q⁻¹ n`.
  let σ := Derivation.basePointsAdjointLieEquiv (D.φ Φ)
  have hT (x) : T (σ x) = Derivation.adDerivation E
      ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (D.φ Φ)) (T x) := by
    rw [Derivation.basePointsAdjointLieEquiv_apply, Derivation.cotangentDualLieEquiv_apply,
      Derivation.cotangentLinearEquiv_basePointsRepresentation,
      Derivation.adjointRepresentation_apply,
      Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm,
      Derivation.cotangentDualLieEquiv_apply]
  have hσ (x) : (D.algebraicComp _).r Φ x = σ x := by
    rw [algebraicComp_r, Derivation.basePointsAdjointLieEquiv_apply]
  have hσn : σ n = (q : E)⁻¹ • n := by
    have h : T (σ n) = T ((q : E)⁻¹ • n) := by
      rw [hT, map_smul, hn, D.adDerivation_N, hΦ, toAdd_ofAdd, zpow_neg_one]
    exact T.injective h
  -- So `n` spans the image of a line on which `σ` is pure of weight `-2`.
  have hn2 : n ∈ weightPart (q : ℝ) (-2) ((D.algebraicComp _).r Φ) := by
    have hq2 : IsWeilNumber (q : ℝ) (-2) (q : E)⁻¹ := by
      simpa using isWeilNumber_ratCast_zpow (K := E) (q := (q : ℚ)) (by exact_mod_cast hq) (-1)
    have h := (LinearMap.toSpanSingleton E _ n).map_weightPart_le (q := (q : ℝ)) (n := -2)
      (F := (q : E)⁻¹ • (1 : End E E)) (G := (D.algebraicComp _).r Φ)
      (LinearMap.ext_ring (by simpa using (hσ n).trans hσn))
    rw [weightPart_eq_top_iff.2 (isPure_smul_one hq2)] at h
    exact h ⟨1, Submodule.mem_top, one_smul E n⟩
  rw [hadN] at hgr
  obtain ⟨h, e, t, hh⟩ := exists_isSl2Triple_of_isMonodromyGrading_ad hgr hn2 hn0
  refine ⟨T h, T e, hn ▸ t.mapLieEquiv T, ?_⟩
  rw [← hT]
  exact congrArg T (hh σ.toLieHom _ (inv_ne_zero (by exact_mod_cast (by omega : q ≠ 0))) hσn
    fun x hx ↦ hσ x ▸ weightPart_le_comap hx)

end TauCeti.GroupWeilDeligneParameter
