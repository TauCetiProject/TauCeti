/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.DiscSlash
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Moebius.Bol
import TauCeti.RingTheory.Derivation.Basic

/-!
# Partial theta operators for analytic weights

Suppose the expansion of an analytic weight at the identity is `p(X) (1 + Xᵢ)^n` with
`∂ᵢ p = 0`. This includes weights of classical shape in coordinate `i`, even if the
other coordinates are nonalgebraic. On substituting `Xⱼ = σⱼ(c/d) zⱼ`, the factor
becomes `u(z) (σᵢ(c) zᵢ + σᵢ(d))^n` with `∂ᵢ u = 0`. Thus Bol's identity applies to
every matrix in `Σ₀(I)`, including the local matrices of the action on residue discs.

* `TauCeti.MvPowerSeries.AnalyticWeight.iterate_restrictedPDeriv_automorphyFactor_slash`
  intertwines the slash operators with the target of weight `-n-2` in coordinate `i`
  and determinant twist `σᵢ(det)^(n+1)`.
* `TauCeti.MvPowerSeries.AnalyticWeight.iterate_restrictedPDeriv_automorphyFactor_discSlash`
  gives the identity on families of discs with an additional scalar character on both sides.
* `TauCeti.MvPowerSeries.AnalyticWeight.iterate_restrictedPDeriv_automorphyFactor_toDiscs`
  accounts for the change of scale between the global and local coordinates.
* `iterate_restrictedPDeriv_automorphyFactor_toDiscs_eq_zero_iff`, in the namespace
  `TauCeti.MvPowerSeries.AnalyticWeight`, shows that restriction to a disc preserves the kernel of
  the partial theta operator when no `σⱼ(π)` is a zero divisor.

`AnalyticWeight.iterate_restrictedPDeriv_automorphyFactor_refineDiscs` gives the
derivative scaling law between coarse and fine residue-disc charts.

## References

* K. Buzzard, *On p-adic families of automorphic forms*, §7.
-/

public section

open MvPowerSeries MulOpposite TauCeti.Matrix

namespace TauCeti.MvPowerSeries

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] {k : ℕ}
  {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]

namespace AnalyticWeight

variable {O : Type*} [CommRing O] {I : Ideal O} {hI : I ≤ Ring.jacobson O}
  {σ : Fin k → O →+* R} (κ : AnalyticWeight R σ r)
  (hσ : ∀ i x, ‖σ i x‖ ≤ 1) (hσI : ∀ i, ∀ y ∈ I, ‖σ i y‖ ≤ r i) (hr : ∀ i, r i < 1)
  {i : Fin k} {n : ℕ} {p : IsRestricted.subring (R := R) r}
  (hp : restrictedPDeriv i p = 0)
  (he : κ.expansion = p * (1 + ⟨X i, isRestricted_monomial r (Finsupp.single i 1) 1⟩) ^ n)

include hp he in
/-- **Classical shape of the factor** in coordinate `i`. The residual factor is killed by
`∂ᵢ`, since each substituted argument depends on its own variable alone. -/
theorem exists_factor_eq_mul_moebiusDenom_pow (γ : sigma0Submonoid I hI) :
    ∃ u : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ),
      κ.factor hσI γ = u * moebiusDenom i ((σ i).mapMatrix (γ : Matrix (Fin 2) (Fin 2) O)) ^ n ∧
        restrictedPDeriv i u = 0 := by
  let dInv := σ i ↑(sigma0LowerRightUnit γ)⁻¹
  have hd : algebraMap R (IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) dInv *
      algebraMap R _ (σ i ((γ : Matrix (Fin 2) (Fin 2) O) 1 1)) = 1 := by
    rw [← map_mul, ← map_mul, ← coe_sigma0LowerRightUnit, Units.inv_mul, map_one, map_one]
  have hL : 1 + factorArg σ γ i = algebraMap R _ dInv *
      moebiusDenom i ((σ i).mapMatrix (γ : Matrix (Fin 2) (Fin 2) O)) := by
    simp only [factorArg_apply, moebiusDenom_def, RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.smul_def, map_mul, mul_add, hd]
    dsimp only [dInv]
    ring
  have hsub : restrictedPDeriv i
      (restrictedAnalyticSubst (factorArg σ γ) (norm_factorArg_le hσI γ) p) = 0 :=
    restrictedPDeriv_restrictedAnalyticSubst_eq_zero_of_eq_zero
      (fun j hj ↦ by simp [factorArg_apply, restrictedPDeriv_X_of_ne hj]) hp
  refine ⟨κ.char (sigma0LowerRightUnit γ) •
    (restrictedAnalyticSubst (factorArg σ γ) (norm_factorArg_le hσI γ) p *
      algebraMap R _ dInv ^ n), ?_, ?_⟩
  · rw [factor_def, he, map_mul, map_pow, map_add, map_one, restrictedAnalyticSubst_X,
      hL, mul_pow, smul_mul_assoc, mul_assoc]
  · simp [Derivation.leibniz, Derivation.leibniz_pow, hsub]

variable [NormOneClass R]

include hp he in
/-- The partial theta operator of order `n+1` intertwines the slash operators of an
analytic weight of classical shape in coordinate `i` with those of its theta target. -/
theorem iterate_restrictedPDeriv_automorphyFactor_slash (γ : sigma0Submonoid I hI)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (restrictedPDeriv i)^[n + 1] ((κ.automorphyFactor hσ hσI hr).slash (op γ) f) =
      ((κ.automorphyFactor hσ hσI hr).thetaTarget i (fun _ _ hj ↦ by simp [hj]) (n + 1)).slash
        (op γ) ((restrictedPDeriv i)^[n + 1] f) := by
  obtain ⟨u, hu, hd⟩ := κ.exists_factor_eq_mul_moebiusDenom_pow hσI hp he γ
  exact RestrictedAutomorphyFactor.iterate_restrictedPDeriv_slash _ _ _
    (κ.automorphyFactor_subst hσ hσI hr γ i)
    ((κ.automorphyFactor_factor hσ hσI hr γ).trans hu) hd f

variable {π : O} (s : O ⧸ Ideal.span {π} → O)

include hp he in
/-- **Partial theta on residue discs.** The derivative is taken in each disc coordinate.
An arbitrary scalar twist, such as the original determinant character, is preserved. -/
theorem iterate_restrictedPDeriv_automorphyFactor_discSlash (hπ : IsRegular π)
    (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a)
    (χ : sigma0Submonoid I hI →* R) (γ : sigma0Submonoid I hI)
    (f : O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (fun a ↦ (restrictedPDeriv i)^[n + 1]
      (((κ.automorphyFactor hσ hσI hr).twist χ).discSlash hπ s hs (op γ) f a)) =
      (((κ.automorphyFactor hσ hσI hr).thetaTarget i
        (fun _ _ hj ↦ by simp [hj]) (n + 1)).twist χ).discSlash hπ s hs (op γ)
          (fun a ↦ (restrictedPDeriv i)^[n + 1] (f a)) := by
  funext a
  rw [RestrictedAutomorphyFactor.discSlash_apply, RestrictedAutomorphyFactor.discSlash_apply,
    RestrictedAutomorphyFactor.twist_slash_apply, RestrictedAutomorphyFactor.twist_slash_apply,
    Algebra.smul_def, Derivation.iterate_apply_mul_of_apply_eq_zero _ (by simp),
    ← Algebra.smul_def, κ.iterate_restrictedPDeriv_automorphyFactor_slash hσ hσI hr hp he]

/-- In the chart `z = s(a) + π w`, taking `l` derivatives in `wᵢ` after restriction
multiplies the restriction of the `zᵢ`-derivative by `σᵢ(π)^l`. -/
theorem iterate_restrictedPDeriv_automorphyFactor_toDiscs (i : Fin k) (l : ℕ)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) (a : O ⧸ Ideal.span {π}) :
    (restrictedPDeriv i)^[l] ((κ.automorphyFactor (hI := hI) hσ hσI hr).toDiscs s f a) =
      σ i π ^ l • (κ.automorphyFactor (hI := hI) hσ hσI hr).toDiscs s
        ((restrictedPDeriv i)^[l] f) a := by
  simp only [RestrictedAutomorphyFactor.toDiscs_apply, automorphyFactor_slash_sigma0Chart_apply,
    iterate_restrictedPDeriv_restrictedAffine]

/-- Taking `l` derivatives in the selected coordinate of a refining chart
gives the restriction of the `l`-fold coarse chart derivative scaled by `σ i π' ^ l`.
The representatives satisfy the quotient section laws `hs` and `hs'`.
The weight maps use a commutative base ring `O` and a complete ultrametric normed commutative
coefficient ring with `‖(1 : R)‖ = 1`. The radii satisfy `0 < r i < 1`. Here `hI` puts `I`
in the Jacobson radical,
and `hσ` and `hσI` bound `‖σ i x‖` by one on `O` and by `r i` on `I`. -/
theorem iterate_restrictedPDeriv_automorphyFactor_refineDiscs (π' : O)
    (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a)
    (s' : O ⧸ Ideal.span {π * π'} → O)
    (hs' : ∀ b, Ideal.Quotient.mk (Ideal.span {π * π'}) (s' b) = b)
    (i : Fin k) (l : ℕ)
    (f : O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) (fun _ : Fin k ↦ (1 : ℝ)))
    (b : O ⧸ Ideal.span {π * π'}) :
    (restrictedPDeriv i)^[l]
        ((κ.automorphyFactor (hI := hI) hσ hσI hr).refineDiscs π' s hs s' hs' f b) =
      σ i π' ^ l • (κ.automorphyFactor (hI := hI) hσ hσI hr).refineDiscs π' s hs s' hs'
        (fun a ↦ (restrictedPDeriv i)^[l] (f a)) b := by
  simp only [RestrictedAutomorphyFactor.refineDiscs_apply, sigma0RefineChart_def,
    automorphyFactor_slash_sigma0Chart_apply, iterate_restrictedPDeriv_restrictedAffine]

/-- **Restriction to a residue disc preserves the kernel of `∂ᵢˡ`** when no `σⱼ(π)` is a zero
divisor: a function on the closed unit polydisc is killed by `∂ᵢˡ` exactly when its restriction
to one disc, in the chart `z = s(a) + π w`, is killed by `∂ᵢˡ` in `wᵢ`. This is the case of the
chart of `TauCeti.MvPowerSeries.iterate_restrictedPDeriv_restrictedAffine_eq_zero_iff`. Over a
ring without additive torsion both conditions say that the function has degree less than `l` in
the `i`-th coordinate (`TauCeti.MvPowerSeries.iterate_restrictedPDeriv_eq_zero_iff`). -/
theorem iterate_restrictedPDeriv_automorphyFactor_toDiscs_eq_zero_iff
    (hπ : ∀ j, σ j π ∈ nonZeroDivisors R) (i : Fin k) (l : ℕ)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) (a : O ⧸ Ideal.span {π}) :
    (restrictedPDeriv i)^[l] ((κ.automorphyFactor (hI := hI) hσ hσI hr).toDiscs s f a) = 0 ↔
      (restrictedPDeriv i)^[l] f = 0 := by
  simpa only [RestrictedAutomorphyFactor.toDiscs_apply, automorphyFactor_slash_sigma0Chart_apply]
    using iterate_restrictedPDeriv_restrictedAffine_eq_zero_iff _ _ _ _ hπ i l f

end AnalyticWeight

end TauCeti.MvPowerSeries
