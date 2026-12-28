/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.Basis
public import TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.Omega
import Mathlib.LinearAlgebra.Basis.SMul
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.AlgebraicIndependent.Inversion

/-!
# The dual Macdonald functions and conjugation of partitions

The dual Macdonald function `Q_λ(q,t)` is `P_λ(q,t)` divided by its squared norm for the
`(q,t)`-scalar product. Over a field of characteristic zero with algebraically independent
parameters these functions form the basis dual to the Macdonald basis in each degree.
In a fixed degree it suffices that neither parameter is a root of unity and the eigenvalues
of the first difference operator are pairwise distinct. Conjugation uses this separation
also for the swapped parameters.
In particular, pairing against `Q_λ` gives the coefficient of `P_λ`, and conversely.

Macdonald's endomorphism `ω_(q,t)` exchanges the two bases, swapping the parameters and
conjugating the partition. Its inverse is `ω_(t,q)`.
For the triangularity in this duality, the coefficient of `m_μ` in `ω_(q,t) Q_λ` is the
coefficient of `P_λ` in `e_μ`. The latter is zero unless `μ'` dominates `λ`, and is one
when `μ' = λ`, by the unitriangularity of both the elementary and the Macdonald functions
in the monomial basis.

Simultaneous inversion of the parameters leaves `P_λ` fixed and scales `Q_λ` by
`(q/t)^n`, where `n` is the size of the partition. This follows from the scaling of the
scalar product in degree `n`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995],
  Chapter VI, §§4–5, for the normalization and duality of the Macdonald functions.
-/

public section

namespace TauCeti.Macdonald

open TauCeti.SymmetricFunction

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- The normalization factor `b_λ(q,t) = ⟨P_λ, P_λ⟩_(q,t)⁻¹`. It is zero if the norm vanishes. -/
noncomputable def macdonaldB (q : K) (t : Kˣ) (lam : n.Partition) : K :=
  (macdonaldHallInner K q t (DirectSum.of _ n (stableMacdonaldP q t lam))
    (DirectSum.of _ n (stableMacdonaldP q t lam)))⁻¹

/-- The defining inverse norm of the Macdonald normalization factor. -/
theorem macdonaldB_def (q : K) (t : Kˣ) (lam : n.Partition) :
    macdonaldB q t lam = (macdonaldHallInner K q t (DirectSum.of _ n (stableMacdonaldP q t lam))
      (DirectSum.of _ n (stableMacdonaldP q t lam)))⁻¹ :=
  (rfl)

/-- The dual Macdonald function `Q_λ(q,t) = b_λ(q,t) P_λ(q,t)`. As for `stableMacdonaldP`,
agreement with the classical function is asserted for generic parameters. In particular this
definition returns zero at a vanishing norm. -/
noncomputable def stableMacdonaldQ (q : K) (t : Kˣ) (lam : n.Partition) :
    stableSymmetricSubmodule K n :=
  macdonaldB q t lam • stableMacdonaldP q t lam

/-- The normalization relating the two Macdonald functions. -/
theorem stableMacdonaldQ_def (q : K) (t : Kˣ) (lam : n.Partition) :
    stableMacdonaldQ q t lam = macdonaldB q t lam • stableMacdonaldP q t lam :=
  (rfl)

section DualBasis

variable {q : K} {t : Kˣ} (hq : ∀ r, 0 < r → q ^ r ≠ 1)
  (ht : ∀ r, 0 < r → (t : K) ^ r ≠ 1)
  (hinj : Function.Injective (eigenvalue q (t : K) n 1 : n.Partition → K))
include hq ht hinj

/-- The Macdonald normalization factor is nonzero under eigenvalue separation when neither
parameter is a root of unity. -/
theorem macdonaldB_ne_zero (lam : n.Partition) : macdonaldB q t lam ≠ 0 := by
  rw [macdonaldB_def]
  exact inv_ne_zero (macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_self_ne_zero
    hq ht hinj lam)

/-- Pairing with `Q_μ` extracts the coefficient of `P_μ`. -/
theorem macdonaldHallInner_of_of_stableMacdonaldQ (x : stableSymmetricSubmodule K n)
    (μ : n.Partition) :
    macdonaldHallInner K q t (DirectSum.of _ n x) (DirectSum.of _ n (stableMacdonaldQ q t μ)) =
      (stableMacdonaldPBasis (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj)).repr x μ := by
  rw [stableMacdonaldQ_def, DirectSum.of_smul, map_smul, smul_eq_mul, macdonaldB_def,
    macdonaldHallInner_of_of_stableMacdonaldP hq ht hinj x μ, mul_comm, mul_inv_cancel_right₀
      (macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_self_ne_zero hq ht hinj μ)]

/-- **Duality of the Macdonald functions** for the `(q,t)`-scalar product. -/
theorem macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldQ (lam μ : n.Partition) :
    macdonaldHallInner K q t (DirectSum.of _ n (stableMacdonaldP q t lam))
      (DirectSum.of _ n (stableMacdonaldQ q t μ)) = if lam = μ then 1 else 0 := by
  rw [macdonaldHallInner_of_of_stableMacdonaldQ hq ht hinj,
    ← stableMacdonaldPBasis_apply (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj),
    Module.Basis.repr_self_apply]

/-- The basis of the symmetric functions of degree `n` formed by the `Q_λ(q,t)`. -/
noncomputable def stableMacdonaldQBasis :
    Module.Basis n.Partition K (stableSymmetricSubmodule K n) :=
  (stableMacdonaldPBasis (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj)).isUnitSMul
    fun lam ↦ isUnit_iff_ne_zero.mpr (macdonaldB_ne_zero hq ht hinj lam)

/-- The vectors of the dual Macdonald basis are the functions `Q_λ`. -/
@[simp]
theorem stableMacdonaldQBasis_apply (lam : n.Partition) :
    stableMacdonaldQBasis hq ht hinj lam = stableMacdonaldQ q t lam := by
  rw [stableMacdonaldQBasis, Module.Basis.isUnitSMul_apply, stableMacdonaldPBasis_apply,
    stableMacdonaldQ_def]

/-- Pairing with `P_μ` extracts the coefficient of `Q_μ`. -/
theorem macdonaldHallInner_of_of_stableMacdonaldP_eq_repr (x : stableSymmetricSubmodule K n)
    (μ : n.Partition) :
    macdonaldHallInner K q t (DirectSum.of _ n x) (DirectSum.of _ n (stableMacdonaldP q t μ)) =
      (stableMacdonaldQBasis hq ht hinj).repr x μ := by
  rw [macdonaldHallInner_of_of_stableMacdonaldP hq ht hinj, stableMacdonaldQBasis,
    Module.Basis.repr_isUnitSMul, Units.smul_def]
  rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, macdonaldB_def, inv_inv, smul_eq_mul,
    mul_comm]

end DualBasis

open scoped TauCeti.DominanceOrder

/-- At a partition `λ` with no strictly dominating monomial in the support of `x`, the
`P_λ`-coordinate of `x` equals its `m_λ`-coordinate. -/
theorem stableMacdonaldPBasis_repr_eq_of_forall_strictlyDominates
    {R : Type*} [CommRing R] [IsDomain R] {q : R} {t : Rˣ}
    (hsep : ∀ lam ν : n.Partition, lam.StrictlyDominates ν →
      IsUnit (eigenvalue q (t : R) n 1 lam - eigenvalue q (t : R) n 1 ν))
    (x : stableSymmetricSubmodule R n) (lam : n.Partition)
    (hx : ∀ ν, ν.StrictlyDominates lam → (stableMsymmBasis R n).repr x ν = 0) :
    (stableMacdonaldPBasis hsep).repr x lam = (stableMsymmBasis R n).repr x lam := by
  replace hx : ∀ ν, lam < ν → (stableMsymmBasis R n).repr x ν = 0 := by
    simpa only [DominanceOrder.partition_lt_iff, Nat.Partition.strictlyDominates_iff,
      ne_comm (a := lam)] using hx
  induction lam using WellFoundedGT.induction with | _ lam ih
  conv_rhs => rw [← (stableMacdonaldPBasis hsep).sum_repr x]
  rw [map_sum, sum_apply, Finset.sum_eq_single lam (fun ν _ hne ↦ ?_) (by simp), map_smul,
    smul_apply, stableMacdonaldPBasis_apply,
    stableMsymmBasis_repr_stableMacdonaldP_self (hsep lam), smul_eq_mul, mul_one]
  rw [map_smul, smul_apply, stableMacdonaldPBasis_apply]
  by_cases h : ν.Dominates lam
  · have hlt : lam < ν := lt_of_le_of_ne h hne.symm
    rw [ih ν hlt (fun ρ hρ ↦ hx ρ (hlt.trans hρ)), hx ν hlt, zero_smul]
  · rw [stableMsymmBasis_repr_stableMacdonaldP_eq_zero q t h, smul_zero]

section Conjugation

private theorem of_macdonaldOmega_of (q t : K) (x : stableSymmetricSubmodule K n) :
    DirectSum.of _ n (macdonaldOmega K q t (DirectSum.of _ n x) n) =
      macdonaldOmega K q t (DirectSum.of _ n x) := by
  rw [macdonaldOmega_eq_psumScale, ← psumScale_of_apply, DirectSum.of_eq_same]

/-- The monomial coordinates of the image of `Q_λ` under Macdonald's endomorphism are
the coefficients of `P_λ` in the products of elementary symmetric functions. -/
theorem stableMsymmBasis_repr_macdonaldOmega_of_stableMacdonaldQ
    {q : K} {t : Kˣ} (hq : ∀ r, 0 < r → q ^ r ≠ 1) (ht : ∀ r, 0 < r → (t : K) ^ r ≠ 1)
    (hinj : Function.Injective (eigenvalue q (t : K) n 1 : n.Partition → K))
    (lam μ : n.Partition) :
    (stableMsymmBasis K n).repr
        (macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldQ q t lam)) n) μ =
      (stableMacdonaldPBasis (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj)).repr
        (stableEsymmPart K μ) lam := by
  rw [← stableHallInner_stableHsymmPart_left, ← hallInner_of_of, of_macdonaldOmega_of]
  rw [macdonaldOmega_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hallInner_omega_left,
    omega_of_stableHsymmPart, hallInner_psumScale_right]
  rw [← macdonaldHallInner_of_of_stableMacdonaldQ hq ht hinj, macdonaldHallInner_def]

variable {q t : Kˣ} (hq : ∀ r, 0 < r → (q : K) ^ r ≠ 1)
  (ht : ∀ r, 0 < r → (t : K) ^ r ≠ 1)
  (hinj : Function.Injective (eigenvalue (q : K) (t : K) n 1 : n.Partition → K))
include hq ht hinj

/-- The image of `Q_(λ')` is monic triangular at `λ`: outside the strictly lower terms its
monomial coordinates are those of `e_μ` at `λ'`. -/
private theorem repr_omegaQ_of_not_strictlyDominates {lam μ : n.Partition}
    (h : ¬ lam.StrictlyDominates μ) :
    (stableMsymmBasis K n).repr
        (macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldQ (q : K) t lam.conjugate)) n) μ =
      (μ.zeroOneMatrixCount lam.conjugate : K) := by
  rw [stableMsymmBasis_repr_macdonaldOmega_of_stableMacdonaldQ hq ht hinj,
    stableMacdonaldPBasis_repr_eq_of_forall_strictlyDominates,
    stableMsymmBasis_repr_stableEsymmPart]
  intro ν hν
  have hz : μ.zeroOneMatrixCount ν = 0 := by
    by_contra hn
    have hle := Nat.Partition.zeroOneMatrixCount_ne_zero_iff.mp hn
    obtain ⟨h₁, h₂⟩ := Nat.Partition.strictlyDominates_iff.mp hν
    have hlt : μ.conjugate.StrictlyDominates lam.conjugate :=
      Nat.Partition.strictlyDominates_iff.mpr
        ⟨hle.trans h₁, fun he ↦ h₂ (h₁.antisymm (he ▸ hle))⟩
    exact h (by simpa only [Nat.Partition.conjugate_conjugate] using hlt.conjugate)
  rw [stableMsymmBasis_repr_stableEsymmPart, hz, Nat.cast_zero]

variable (hinj' : Function.Injective (eigenvalue (t : K) (q : K) n 1 : n.Partition → K))
include hinj'

/-- **Macdonald duality for `Q`**: the image of `Q_λ(q,t)` under `ω_(q,t)` is `P_(λ')(t,q)`. -/
theorem macdonaldOmega_of_stableMacdonaldQ (lam : n.Partition) :
    macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldQ (q : K) t lam)) =
      DirectSum.of _ n (stableMacdonaldP (t : K) q lam.conjugate) := by
  let f (μ : n.Partition) :=
    macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldQ (q : K) t μ.conjugate)) n
  have hf (μ : n.Partition) : DirectSum.of _ n (f μ) =
      macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldQ (q : K) t μ.conjugate)) :=
    of_macdonaldOmega_of _ _ _
  suffices f lam.conjugate = stableMacdonaldP (t : K) q lam.conjugate by
    rw [← this, hf, Nat.Partition.conjugate_conjugate]
  apply eq_stableMacdonaldP_of_macdonaldHallInner_eq_zero ht hq hinj'
  · intro μ
    rw [repr_omegaQ_of_not_strictlyDominates hq ht hinj (lam := μ) (μ := μ) (by simp)]
    simp
  · intro μ ν hne
    by_contra h
    have hz : ν.zeroOneMatrixCount μ.conjugate = 0 := by
      simpa only [← not_ne_iff, Nat.Partition.zeroOneMatrixCount_ne_zero_iff,
        Nat.Partition.conjugate_dominates_conjugate_iff] using h
    apply hne
    rw [repr_omegaQ_of_not_strictlyDominates hq ht hinj
      (fun hs ↦ h (Nat.Partition.strictlyDominates_iff.mp hs).1), hz, Nat.cast_zero]
  · intro μ ν h
    have hne := (Nat.Partition.strictlyDominates_iff.mp h.conjugate).2.symm
    rw [hf, hf, macdonaldHallInner_macdonaldOmega_macdonaldOmega, stableMacdonaldQ_def,
      DirectSum.of_smul, map_smul, LinearMap.smul_apply,
      macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldQ hq ht hinj,
      ite_eq_right hne, smul_zero]

/-- **Macdonald duality for `P`**: the image of `P_λ(q,t)` under `ω_(q,t)` is `Q_(λ')(t,q)`. -/
theorem macdonaldOmega_of_stableMacdonaldP (lam : n.Partition) :
    macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldP q t lam)) =
      DirectSum.of _ n (stableMacdonaldQ (t : K) q lam.conjugate) := by
  have h := macdonaldOmega_of_stableMacdonaldQ ht hq hinj' hinj lam.conjugate
  rw [Nat.Partition.conjugate_conjugate] at h
  rw [← h, macdonaldOmega_macdonaldOmega ht hq]

end Conjugation

section Inversion

variable {k : Type*} [CommRing k] [Algebra k K] {q : K} {t : Kˣ}
  (hqt : AlgebraicIndependent k ![q, (t : K)])
include hqt

/-- **Simultaneous inversion of the parameters** leaves the monic Macdonald functions fixed. -/
theorem stableMacdonaldP_inv_inv (lam : n.Partition) :
    stableMacdonaldP q⁻¹ t⁻¹ lam = stableMacdonaldP q t lam := by
  have hi : AlgebraicIndependent k ![q⁻¹, (↑t⁻¹ : K)] := by
    convert hqt.inv using 1
    ext i
    fin_cases i <;> simp
  have : Nontrivial k := (algebraMap k K).domain_nontrivial
  have hq₀ : q ≠ 0 := by simpa using hqt.ne_zero 0
  have hq : ∀ r, 0 < r → q ^ r ≠ 1 := fun _ hr ↦ by
    simpa using (hqt.transcendental 0).pow_ne_one hr
  have ht : ∀ r, 0 < r → (t : K) ^ r ≠ 1 := fun _ hr ↦ by
    simpa using (hqt.transcendental 1).pow_ne_one hr
  have hinj := eigenvalue_one_injective (n := n) hqt
  symm
  apply eq_stableMacdonaldP_of_macdonaldHallInner_eq_zero
    (fun _ hr ↦ by simpa using (hi.transcendental 0).pow_ne_one hr)
    (fun _ hr ↦ by simpa using (hi.transcendental 1).pow_ne_one hr)
    (eigenvalue_one_injective hi)
  · exact fun μ ↦ stableMsymmBasis_repr_stableMacdonaldP_self
      (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj μ)
  · exact fun _ _ h ↦ by_contra fun hn ↦ h (stableMsymmBasis_repr_stableMacdonaldP_eq_zero q t hn)
  · intro μ ν h
    rw [Units.val_inv_eq_inv_val, macdonaldHallInner_inv_inv_of_of hq₀ t.ne_zero,
      macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_of_ne hq ht
        (hinj.ne (Nat.Partition.strictlyDominates_iff.mp h).2), mul_zero]

/-- Under simultaneous inversion the inverse squared norm scales by `(q/t)^n`. -/
theorem macdonaldB_inv_inv (lam : n.Partition) :
    macdonaldB q⁻¹ t⁻¹ lam = (q / (t : K)) ^ n * macdonaldB q t lam := by
  have : Nontrivial k := (algebraMap k K).domain_nontrivial
  have hq : q ≠ 0 := by simpa using hqt.ne_zero 0
  rw [macdonaldB_def, stableMacdonaldP_inv_inv hqt, Units.val_inv_eq_inv_val,
    macdonaldHallInner_inv_inv_of_of hq t.ne_zero, mul_inv, ← inv_pow, inv_div, macdonaldB_def]

/-- Under simultaneous inversion the dual Macdonald functions scale by `(q/t)^n`. -/
theorem stableMacdonaldQ_inv_inv (lam : n.Partition) :
    stableMacdonaldQ q⁻¹ t⁻¹ lam = (q / (t : K)) ^ n • stableMacdonaldQ q t lam := by
  rw [stableMacdonaldQ_def, macdonaldB_inv_inv hqt, stableMacdonaldP_inv_inv hqt, mul_smul,
    stableMacdonaldQ_def]

end Inversion

end TauCeti.Macdonald
