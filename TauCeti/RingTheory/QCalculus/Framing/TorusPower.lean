/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.Torus
public import TauCeti.RingTheory.KoszulComplex.DividedMap
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Divided power substitution on the logarithmic q-de Rham complex

The toric substitution `Tᵢ ↦ Tᵢ^p` intertwines logarithmic differentiation at
`q^p` with differentiation at `q` up to the factor `[p]_q`. For regular
`[p]_q` this yields a map into the normalized décalage, with no residual power
of `[p]_q` on the individual components. This is the coefficient-linear
toric calculation underlying the Frobenius comparison.
-/

public section

noncomputable section

open CategoryTheory AddMonoidAlgebra TauCeti.QCrys

namespace TauCeti.QTorus

variable {R ι : Type*} [CommRing R] (q : Rˣ) (p : ℕ)

local notation "A" => AddMonoidAlgebra R (ι →₀ ℤ)

/-- Raise every Laurent coordinate to the same power. -/
def powerSubstitution : A →ₐ[R] A :=
  mapDomainAlgHom R R (DistribSMul.toAddMonoidHom (ι →₀ ℤ) p)

@[simp]
lemma powerSubstitution_single (m : ι →₀ ℤ) (r : R) :
    powerSubstitution p (single m r) = single (p • m) r := by
  exact mapDomain_single (f := fun m : ι →₀ ℤ ↦ p • m)

lemma logDerivative_powerSubstitution (s : ι) (x : A) :
    logDerivative q s (powerSubstitution p x) =
      qInteger (q : R) p • powerSubstitution p (logDerivative (q ^ p) s x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  | single m r =>
    rw [powerSubstitution_single, logDerivative_single, logDerivative_single,
      powerSubstitution_single, smul_apply, nsmul_eq_mul, laurentQInteger_mul,
      laurentQInteger_natCast, zpow_natCast, smul_single, smul_eq_mul, mul_left_comm]

lemma pairwise_commute_logDerivative :
    Pairwise fun s t : ι ↦ Commute (logDerivative q s) (logDerivative q t) :=
  fun s t _ ↦ LinearMap.ext (logDerivative_comm q s t)

/-- The logarithmic model, defined for any unit parameter, including `q = 1`. -/
abbrev logComplex (ι : Type*) [LinearOrder ι] :=
  koszulCochainComplex (logDerivative q (ι := ι)) (pairwise_commute_logDerivative q)

/-- The chain map induced by the power substitution, divided by `[p]_q` in the
target differential. -/
@[expose]
def dividedPowerMap (ι : Type*) [LinearOrder ι] (hp : IsSMulRegular R (qInteger (q : R) p)) :
    logComplex (q ^ p) ι ⟶ (logComplex q ι).principalDecalage (qInteger (q : R) p)
      (isSMulRegular_koszulCochainComplex_X _ _ (isSMulRegular_torus hp)) :=
  koszulPrincipalDecalageLift _ _ (isSMulRegular_torus hp) (powerSubstitution p).toLinearMap
    (logDerivative_powerSubstitution q p)

variable [LinearOrder ι]

@[simp]
lemma dividedPowerMap_f_apply (hp : IsSMulRegular R (qInteger (q : R) p)) (n : ℤ)
    (x : (logComplex (q ^ p) ι).X n) (J : Finset ι) :
    ((dividedPowerMap q p ι hp).f n x).val.val J = powerSubstitution p (x.val J) := by
  erw [dividedPowerMap, koszulPrincipalDecalageLift_f_apply]
  rfl

end TauCeti.QTorus
