/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.WittVector.BaseChange
import TauCeti.RingTheory.Regular.TensorProduct
import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Regularity of the prime after tensoring with Witt vectors

Adapted from `New.Variety.isSMulRegular_tensor_witt` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

open TensorProduct

namespace WittVector

private theorem exact_nsmul_constantCoeff (p : ℕ) [Fact p.Prime] (A : Type*)
    [CommRing A] [CharP A p] [PerfectRing A p] :
    Function.Exact (fun x : WittVector p A ↦ p • x) (constantCoeff : WittVector p A →+* A) :=
  fun x ↦ by
    simpa [dvd_iff_exists_eq_mul_right, eq_comm, nsmul_eq_mul] using
      coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius A p) x

variable (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CharP A p] [PerfectRing A p]
  [CommRing B] [CharP B p] [PerfectRing B p] [Algebra A B]
  [Algebra (WittVector p A) A] [Algebra (WittVector p A) B]
  [Algebra (WittVector p A) (WittVector p B)] [IsScalarTower (WittVector p A) A B]

/-- Tensoring with the Witt vectors of a perfect flat algebra preserves regularity of `p`. -/
theorem isSMulRegular_p_tensor [Module.Flat A B] {M : Type*} [AddCommGroup M]
    [Module (WittVector p A) M]
    (hA : algebraMap (WittVector p A) A = constantCoeff)
    (hB : algebraMap (WittVector p A) (WittVector p B) = WittVector.map (algebraMap A B))
    (hM : IsSMulRegular M p) : IsSMulRegular (M ⊗[WittVector p A] WittVector p B) p := by
  have hsmul (a : WittVector p A) (b : WittVector p B) : (a • b).coeff 0 = a • b.coeff 0 := by
    rw [Algebra.smul_def, Algebra.smul_def, hB, ← constantCoeff_apply, map_mul,
      constantCoeff_apply, map_coeff, IsScalarTower.algebraMap_apply (WittVector p A) A B,
      hA]
    rfl
  let f := constantCoeffLinearMap p hsmul
  have hf_exact : Function.Exact (fun x : WittVector p B ↦ (p : WittVector p A) • x) f := by
    intro x
    have hfx : f x = constantCoeff x := constantCoeffLinearMap_apply p hsmul x
    rw [hfx]
    simp_rw [Nat.cast_smul_eq_nsmul]
    exact exact_nsmul_constantCoeff p B x
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx⟩ := constantCoeff_surjective (p := p) (R := B) y
    exact ⟨x, (constantCoeffLinearMap_apply p hsmul x).trans hx⟩
  have hWB : IsSMulRegular (WittVector p B) (p : WittVector p A) := by
    rw [← isSMulRegular_algebraMap_iff (WittVector p B), map_natCast]
    exact (isRegular_natCast (p := p) (R := B)).left.isSMulRegular
  simpa only [IsSMulRegular, Nat.cast_smul_eq_nsmul] using
    hWB.tensorProduct_of_flat_quotient (O := A)
      (by simpa only [hA, Nat.cast_smul_eq_nsmul] using exact_nsmul_constantCoeff p A)
      (by simpa only [hA] using (constantCoeff_surjective (p := p) (R := A))) hf_exact hf_surj
      (show IsSMulRegular M (p : WittVector p A) from
        by simpa only [IsSMulRegular, Nat.cast_smul_eq_nsmul] using hM)

/-- For a perfect algebra over a valuation domain separated for the `t`-adic topology, regularity
of `t` on the algebra ensures that tensoring with its Witt vectors preserves regularity of `p`. -/
theorem isSMulRegular_p_tensor_of_isHausdorff [IsDomain A] [ValuationRing A] {t : A}
    [IsHausdorff (Ideal.span {t}) A] (ht : IsSMulRegular B t)
    {M : Type*} [AddCommGroup M] [Module (WittVector p A) M]
    (hA : algebraMap (WittVector p A) A = constantCoeff)
    (hB : algebraMap (WittVector p A) (WittVector p B) = WittVector.map (algebraMap A B))
    (hM : IsSMulRegular M p) : IsSMulRegular (M ⊗[WittVector p A] WittVector p B) p := by
  have : Module.IsTorsionFree A B := ⟨fun a ha ↦ ht.of_isHausdorff ha.ne_zero⟩
  have : Module.Flat A B := Module.Flat.of_isBezout
  exact isSMulRegular_p_tensor p hA hB hM

end WittVector
