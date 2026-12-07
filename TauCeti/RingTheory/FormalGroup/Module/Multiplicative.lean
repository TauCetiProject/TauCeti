/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Module.Height.RestrictScalars
public import TauCeti.RingTheory.PowerSeries.Binomial
public import Mathlib.NumberTheory.Padics.MahlerBasis
import TauCeti.RingTheory.FormalGroup.BaseChange
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# The multiplicative formal module

Let `A` be a commutative binomial ring, such as `ℤ` or the `p`-adic integers `ℤ_[p]`, and `R` a
commutative `A`-algebra. The multiplicative formal group law `X + Y + X Y` over `R` is a formal
`A`-module, with `a ∈ A` acting by the binomial series `[a](X) = (1 + X) ^ a - 1`
(`TauCeti.FormalModule.𝔾ₘ`). For `A = ℤ_[p]` and `R = 𝔽_p` this is the multiplicative formal
group of height one over `𝔽_p`, on which `p` acts by `(1 + X) ^ p - 1 = X ^ p`; its height is
computed for every formal `ℤ_[p]`-module structure on `X + Y + X Y` in
`TauCeti.FormalModule.height_𝔾ₘ`.

That `[a]` is an endomorphism of the multiplicative law is the identity
`(1 + X + Y + X Y) ^ a = (1 + X) ^ a (1 + Y) ^ a` of binomial series in two variables
(`FormalGroup.subst_𝔾ₘ_binomialSeries`). Over the binomial ring `A` itself, which has no additive
torsion, both sides `S` satisfy `(1 + X) ∂S/∂X = a S` and restrict to `(1 + Y) ^ a` at `X = 0`;
such a solution is unique. The identity over `R` is its image under `A → R`. Multiplicativity of
the action is the composition law `((1 + X) ^ b) ^ a = (1 + X) ^ (a b)` of binomial series
(`PowerSeries.subst_binomialSeries_sub_one`), and additivity is
`(1 + X) ^ (a + b) = (1 + X) ^ a (1 + X) ^ b`.

## Main definitions

* `TauCeti.FormalModule.𝔾ₘ A R`: the multiplicative formal group law over `R` with
  `[a] = (1 + X) ^ a - 1`.

## Main results

* `FormalGroup.subst_𝔾ₘ_binomialSeries`: `(1 + X + Y + X Y) ^ a = (1 + X) ^ a (1 + Y) ^ a`, so
  that `(1 + X) ^ a - 1` is an endomorphism of `X + Y + X Y`
  (`FormalGroup.homDefect_𝔾ₘ_binomialSeries_sub_one`).
* `TauCeti.FormalModule.restrictScalars_𝔾ₘ`: restricting the multiplicative formal `A'`-module
  along a map `A → A'` of binomial rings gives the multiplicative formal `A`-module.
* `TauCeti.FormalModule.height_𝔾ₘ`: every formal `ℤ_[p]`-module structure on `X + Y + X Y` over a
  local `ℤ_[p]`-algebra in which `p` is not a unit has height one.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §1.
* E. Viehmann and K. Ziegler, *Formal moduli of formal `O_K`-modules*, Astérisque 312 (2007),
  57–66, Definition 1.1 and Lemma 2.1.
-/

public section

noncomputable section

open MvPowerSeries
open PowerSeries hiding X

namespace FormalGroup

variable {A : Type*} [CommRing A] [BinomialRing A]

/-- Substituting `g` into the differential equation `(1 + X) d/dX (1 + X) ^ c = c (1 + X) ^ c`. -/
private theorem one_add_mul_subst_derivative_binomialSeries (c : A)
    {g : MvPowerSeries (Fin 2) A} (hg : PowerSeries.HasSubst g) :
    (1 + g) * PowerSeries.subst g (d⁄dX (binomialSeries A c)) =
      c • PowerSeries.subst g (binomialSeries A c) := by
  rw [← PowerSeries.subst_smul hg, ← one_add_X_mul_derivative_binomialSeries,
    PowerSeries.subst_mul hg, PowerSeries.subst_add hg, PowerSeries.subst_X hg,
    ← PowerSeries.coe_substAlgHom hg, map_one]

/-- `S = (1 + X + Y + X Y) ^ c` solves `(1 + X) ∂S/∂X = c S`. -/
private theorem one_add_X_mul_pderiv_subst_𝔾ₘ_binomialSeries (c : A) :
    (1 + X 0) * pderiv 0 (PowerSeries.subst (𝔾ₘ (R := A)).toPowerSeries (binomialSeries A c)) =
      c • PowerSeries.subst (𝔾ₘ (R := A)).toPowerSeries (binomialSeries A c) := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := A)).zero_constantCoeff
  rw [PowerSeries.pderiv_subst hF, ← one_add_mul_subst_derivative_binomialSeries c hF,
    𝔾ₘ_toPowerSeries]
  simp only [map_add, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Derivation.leibniz, smul_eq_mul]
  ring

/-- `S = (1 + X) ^ c (1 + Y) ^ c` solves `(1 + X) ∂S/∂X = c S`. -/
private theorem one_add_X_mul_pderiv_binomialSeries_mul_binomialSeries (c : A) :
    (1 + X 0) * pderiv 0 (PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) A) (binomialSeries A c) *
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) A) (binomialSeries A c)) =
      c • (PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) A) (binomialSeries A c) *
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) A) (binomialSeries A c)) := by
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := A) i
  simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.pderiv_subst (hX 0),
    PowerSeries.pderiv_subst (hX 1), pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    mul_zero, mul_one]
  rw [_root_.zero_add, mul_left_comm, one_add_mul_subst_derivative_binomialSeries c (hX 0),
    mul_smul_comm, mul_comm]

/-- Over the binomial ring itself, `(1 + X + Y + X Y) ^ a = (1 + X) ^ a (1 + Y) ^ a`. Both sides
solve `(1 + X) ∂S/∂X = a S` with value `(1 + Y) ^ a` at `X = 0`, which determines `S` in the
absence of additive torsion. -/
private theorem subst_𝔾ₘ_binomialSeries_self (a : A) :
    PowerSeries.subst (𝔾ₘ (R := A)).toPowerSeries (binomialSeries A a) =
      PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) A) (binomialSeries A a) *
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) A) (binomialSeries A a) := by
  let := BinomialRing.toHasUniqueDiv (R := A)
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := A)).zero_constantCoeff
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := A) i
  have hb : MvPowerSeries.HasSubst (![0, X 1] : Fin 2 → MvPowerSeries (Fin 2) A) :=
    MvPowerSeries.HasSubst.zero_X
  have hBB' : binomialSeries A a * binomialSeries A (-a) = 1 := by
    rw [← binomialSeries_add, add_neg_cancel, binomialSeries_zero]
  -- `Q = (1 + X) ^ (-a) (1 + Y) ^ (-a)` is the inverse of the right-hand side `P`
  set L := PowerSeries.subst (𝔾ₘ (R := A)).toPowerSeries (binomialSeries A a)
  set P := PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) A) (binomialSeries A a) *
    PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) A) (binomialSeries A a)
  set Q := PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) A) (binomialSeries A (-a)) *
    PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) A) (binomialSeries A (-a))
  have hsubst_one (i : Fin 2) : PowerSeries.subst (X i : MvPowerSeries (Fin 2) A)
      (binomialSeries A a * binomialSeries A (-a)) = 1 := by
    rw [hBB', ← PowerSeries.coe_substAlgHom (hX i), map_one]
  have hPQ : P * Q = 1 := by
    rw [mul_mul_mul_comm, ← PowerSeries.subst_mul (hX 0), ← PowerSeries.subst_mul (hX 1),
      hsubst_one, hsubst_one, one_mul]
  suffices hLQ : L * Q = 1 by
    calc L = L * (Q * P) := by rw [mul_comm Q, hPQ, mul_one]
      _ = P := by rw [← mul_assoc, hLQ, one_mul]
  rw [← sub_eq_zero]
  apply eq_zero_of_pderiv_eq_zero_of_subst_eq_zero (i := 0)
  -- `(1 + X) ∂/∂X` multiplies `L` by `a` and `Q` by `-a`, so it kills `L Q`
  · have hu : IsUnit (1 + X 0 : MvPowerSeries (Fin 2) A) :=
      MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    apply hu.mul_left_cancel
    rw [mul_zero, map_sub, Derivation.leibniz, Derivation.map_one_eq_zero, sub_zero, smul_eq_mul,
      smul_eq_mul, mul_add, mul_left_comm, one_add_X_mul_pderiv_binomialSeries_mul_binomialSeries,
      mul_left_comm, one_add_X_mul_pderiv_subst_𝔾ₘ_binomialSeries, mul_smul_comm, mul_smul_comm,
      mul_comm Q L, ← add_smul, neg_add_cancel, zero_smul]
  -- at `X = 0`, `L` and `Q` restrict to `(1 + Y) ^ a` and `(1 + Y) ^ (-a)`
  · have hX₀ : Function.update X 0 0 = (![0, X 1] : Fin 2 → MvPowerSeries (Fin 2) A) := by
      funext s; fin_cases s <;> simp
    rw [hX₀, MvPowerSeries.subst_sub hb, MvPowerSeries.subst_mul hb, MvPowerSeries.subst_mul hb,
      subst_powerSeriesSubst hb hF, subst_powerSeriesSubst hb (hX 0),
      subst_powerSeriesSubst hb (hX 1), (𝔾ₘ (R := A)).zero_add (hX 1), MvPowerSeries.subst_X hb,
      MvPowerSeries.subst_X hb, ← MvPowerSeries.coe_substAlgHom hb, map_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PowerSeries.subst_zero_eq_C_constantCoeff, binomialSeries_constantCoeff, map_one,
      Algebra.algebraMap_self, MvPowerSeries.map_id, one_mul]
    rw [← PowerSeries.subst_mul (hX 1), hsubst_one, sub_self]

variable {R : Type*} [CommRing R] [Algebra A R]

/-- **The binomial series is multiplicative**: `(1 + X + Y + X Y) ^ a = (1 + X) ^ a (1 + Y) ^ a`
for an exponent `a` in a binomial ring `A` and coefficients in any commutative `A`-algebra. -/
theorem subst_𝔾ₘ_binomialSeries (a : A) :
    PowerSeries.subst (𝔾ₘ (R := R)).toPowerSeries (binomialSeries R a) =
      PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) (binomialSeries R a) *
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) (binomialSeries R a) := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := A)).zero_constantCoeff
  have h := congrArg (MvPowerSeries.map (algebraMap A R)) (subst_𝔾ₘ_binomialSeries_self a)
  rw [map_mul, PowerSeries.map_subst hF, PowerSeries.map_subst (PowerSeries.HasSubst.X 0),
    PowerSeries.map_subst (PowerSeries.HasSubst.X 1), map_algebraMap_binomialSeries,
    MvPowerSeries.map_X, MvPowerSeries.map_X, ← FormalGroup.map_toPowerSeries, map_𝔾ₘ] at h
  exact h

/-- The binomial series `(1 + X) ^ a - 1` has zero homomorphism defect for the multiplicative
formal group law, that is, it is an endomorphism of `X + Y + X Y`. -/
theorem homDefect_𝔾ₘ_binomialSeries_sub_one (a : A) :
    (𝔾ₘ (R := R)).homDefect 𝔾ₘ (binomialSeries R a - 1) = 0 := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := R)).zero_constantCoeff
  have h0 : PowerSeries.constantCoeff (binomialSeries R a - 1) = 0 := by simp
  have ha := MvPowerSeries.HasSubst.toMvPowerSeries (σ := Fin 2) h0
  have h1 (g : MvPowerSeries (Fin 2) R) (hg : PowerSeries.HasSubst g) :
      PowerSeries.subst g (binomialSeries R a - 1) =
        PowerSeries.subst g (binomialSeries R a) - 1 := by
    rw [PowerSeries.subst_sub hg, ← PowerSeries.coe_substAlgHom hg, map_one]
  rw [homDefect_eq_zero_iff, h1 _ hF, subst_𝔾ₘ_binomialSeries]
  conv_rhs => rw [𝔾ₘ_toPowerSeries]
  rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_add ha, MvPowerSeries.subst_mul ha,
    MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
  simp only [PowerSeries.toMvPowerSeries_eq_subst, h1 _ (PowerSeries.HasSubst.X _)]
  ring

end FormalGroup

namespace TauCeti.FormalModule

section Multiplicative

variable (A R : Type*) [CommRing A] [BinomialRing A] [CommRing R] [Algebra A R]

/-- The multiplicative formal group law `X + Y + X Y` as a formal `A`-module over a binomial ring
`A`, with `a` acting by the binomial series `[a](X) = (1 + X) ^ a - 1`. -/
def 𝔾ₘ : FormalModule A (FormalGroup.𝔾ₘ (R := R)) where
  isComm := inferInstance
  act a := FormalGroupHom.ofHomDefectEqZero (f := binomialSeries R a - 1) (by simp)
    (FormalGroup.homDefect_𝔾ₘ_binomialSeries_sub_one a)
  coeff_one_act a := by simp [Algebra.smul_def]
  act_one := by
    ext : 1
    simp [binomialSeries_one]
  act_mul a b := by
    ext : 1
    have h1 : PowerSeries.subst (binomialSeries R b - 1) (1 : PowerSeries R) = 1 := by
      rw [← PowerSeries.coe_substAlgHom (TauCeti.hasSubst_binomialSeries_sub_one b), map_one]
    simp [PowerSeries.subst_sub (TauCeti.hasSubst_binomialSeries_sub_one b), h1, mul_comm a b]
  act_add a b := by
    have ha := TauCeti.hasSubst_binomialSeries_sub_one (S := R) a
    have hb := TauCeti.hasSubst_binomialSeries_sub_one (S := R) b
    have hab := MvPowerSeries.hasSubst_finTwo ha hb
    simp only [FormalGroupHom.ofHomDefectEqZero_toPowerSeries, FormalGroup.𝔾ₘ_toPowerSeries,
      MvPowerSeries.subst_add hab, MvPowerSeries.subst_mul hab, MvPowerSeries.subst_X hab,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, binomialSeries_add]
    ring

variable {A R}

/-- The multiplicative formal module acts by `[a] = (1 + X) ^ a - 1`. -/
@[simp]
theorem 𝔾ₘ_act_toPowerSeries (a : A) :
    ((𝔾ₘ A R).act a).toPowerSeries = binomialSeries R a - 1 :=
  FormalGroupHom.ofHomDefectEqZero_toPowerSeries _ _

/-- Restricting the scalars of the multiplicative formal module along a map of binomial rings
gives the multiplicative formal module. -/
@[simp]
theorem restrictScalars_𝔾ₘ {A' : Type*} [CommRing A'] [BinomialRing A'] [Algebra A A']
    [Algebra A' R] [IsScalarTower A A' R] :
    (𝔾ₘ A' R).restrictScalars A = 𝔾ₘ A R := by
  ext a : 1
  simp [binomialSeries_algebraMap]

end Multiplicative

section Height

open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsLocalRing R] [Algebra ℤ_[p] R]
  [IsLocalHom (algebraMap ℤ_[p] R)]

/-- **The multiplicative formal group has height one**: every formal `ℤ_[p]`-module structure on
`X + Y + X Y` over a local `ℤ_[p]`-algebra in which `p` is not a unit, such as `𝔾ₘ ℤ_[p] R`, has
height one, because `p` acts on the special fibre by `(1 + X) ^ p - 1 = X ^ p`. -/
@[simp]
theorem height_𝔾ₘ (ρ : FormalModule ℤ_[p] (FormalGroup.𝔾ₘ (R := R))) : ρ.height = 1 := by
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (residue R), residue_eq_zero_iff, ← map_natCast (algebraMap ℤ_[p] R)]
    exact map_nonunit _ _ PadicInt.irreducible_p.not_isUnit
  rw [ρ.height_eq_formalGroup_height, FormalGroup.map_𝔾ₘ, _root_.FormalGroup.height_𝔾ₘ]

end Height

end TauCeti.FormalModule
