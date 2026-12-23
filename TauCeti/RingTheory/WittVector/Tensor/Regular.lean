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

Let `A → B` be a map of perfect rings of characteristic `p` and `M` a `W(A)`-module on which `p` is
regular. This file shows that `p` stays regular on `M ⊗[W(A)] W(B)` in two situations.

* `WittVector.isSMulRegular_p_tensor`: `B` is flat over `A`.
* `WittVector.isSMulRegular_p_tensor_of_isHausdorff`: `A` is a valuation domain, separated for the
  `t`-adic topology for some `t : A`, and `t` is regular on `B`.

Flatness of `W(B)` over `W(A)` is not assumed: the proof only uses flatness of the reduction of
`W(B)` modulo `p`, which is `B`. In the comparison of period coefficients, `A` is the tilt of the
base and `B` a perfect algebra over it: regularity of `p` makes multiplication by `p` on the
coefficients `M ⊗[W(A)] W(B)` injective, so that a comparison of cohomology may be checked modulo
`p`.

## Provenance

Adapted from `New.Variety.isSMulRegular_tensor_witt` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

open TensorProduct

namespace WittVector

variable (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CharP A p] [PerfectRing A p]
  [CommRing B] [CharP B p] [PerfectRing B p] [Algebra A B]
  [Algebra (WittVector p A) (WittVector p B)]

/-- Tensoring with the Witt vectors of a perfect flat algebra preserves regularity of `p`. -/
theorem isSMulRegular_p_tensor [Module.Flat A B] {M : Type*} [AddCommGroup M]
    [Module (WittVector p A) M]
    (hB : algebraMap (WittVector p A) (WittVector p B) = WittVector.map (algebraMap A B))
    (hM : IsSMulRegular M p) : IsSMulRegular (M ⊗[WittVector p A] WittVector p B) p := by
  -- `W(A)` acts on `A` through the zeroth Witt coordinate, and on `B` through `A`.
  let : Algebra (WittVector p A) A := (constantCoeff : WittVector p A →+* A).toAlgebra
  let : Algebra (WittVector p A) B :=
    ((algebraMap A B).comp (constantCoeff : WittVector p A →+* A)).toAlgebra
  have : IsScalarTower (WittVector p A) A B := IsScalarTower.of_algebraMap_eq' rfl
  have hA : algebraMap (WittVector p A) A = constantCoeff := RingHom.algebraMap_toAlgebra _
  have hsmul (a : WittVector p A) (b : WittVector p B) : (a • b).coeff 0 = a • b.coeff 0 := by
    simp only [Algebra.smul_def, hB, mul_coeff_zero, map_coeff,
      IsScalarTower.algebraMap_apply (WittVector p A) A B, hA, constantCoeff_apply]
  have hWB : IsSMulRegular (WittVector p B) (p : WittVector p A) := by
    rw [← isSMulRegular_algebraMap_iff (WittVector p B), map_natCast]
    exact (isRegular_natCast (p := p) (R := B)).left.isSMulRegular
  simpa only [IsSMulRegular, Nat.cast_smul_eq_nsmul] using
    hWB.tensorProduct_of_flat_quotient (O := A) (f := constantCoeffLinearMap p hsmul)
      (by simpa only [hA, Nat.cast_smul_eq_nsmul] using
        exact_nsmul_constantCoeff p (surjective_frobenius A p))
      (by simpa only [hA] using constantCoeff_surjective (p := p) (R := A))
      (by simpa only [Nat.cast_smul_eq_nsmul] using
        constantCoeffLinearMap_exact p hsmul (surjective_frobenius B p))
      (fun y ↦ by simpa using constantCoeff_surjective (p := p) (R := B) y)
      (show IsSMulRegular M (p : WittVector p A) from
        by simpa only [IsSMulRegular, Nat.cast_smul_eq_nsmul] using hM)

/-- For a perfect algebra over a valuation domain separated for the `t`-adic topology, regularity
of `t` on the algebra ensures that tensoring with its Witt vectors preserves regularity of `p`. -/
theorem isSMulRegular_p_tensor_of_isHausdorff [IsDomain A] [ValuationRing A] {t : A}
    [IsHausdorff (Ideal.span {t}) A] (ht : IsSMulRegular B t)
    {M : Type*} [AddCommGroup M] [Module (WittVector p A) M]
    (hB : algebraMap (WittVector p A) (WittVector p B) = WittVector.map (algebraMap A B))
    (hM : IsSMulRegular M p) : IsSMulRegular (M ⊗[WittVector p A] WittVector p B) p := by
  have : Module.IsTorsionFree A B := ⟨fun a ha ↦ ht.of_isHausdorff ha.ne_zero⟩
  have : Module.Flat A B := Module.Flat.of_isBezout
  exact isSMulRegular_p_tensor p hB hM

end WittVector
