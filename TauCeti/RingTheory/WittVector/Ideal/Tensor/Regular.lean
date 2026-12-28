/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.WittVector.Ideal.Reduction
public import TauCeti.RingTheory.WittVector.Tensor.Regular
import TauCeti.RingTheory.Regular.TensorProduct
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.Algebra.Regular.NatCast

/-!
# Regularity of `p` on tensor products with a Witt ideal

Let `B` be a perfect ring of characteristic `p` and `I` a radical ideal of `B`. The Witt ideal
`W(I)` of `W(B)` reduces onto `I` by the zeroth coordinate, with kernel `p W(I)`
(`WittVector.isSMulReductionMod_idealConstantCoeffLinearMap`). By the flatness criterion
`IsSMulRegular.tensorProduct_of_flat_quotient`, if `I` is flat over `B` then tensoring with `W(I)`
preserves regularity of `p`. This is the regularity input of the comparison through Witt ideals in
the primitive period comparison.

* `WittVector.isSMulRegular_p_tensor_ideal`: regularity of `p` on `M ⊗ W(I)`.
* `WittVector.isSMulRegular_p_tensor_ideal_tensor`: regularity of `p` on `(M ⊗ W(I)) ⊗ W(A)`, for a
  perfect flat `B`-algebra `A`.

## Provenance

Adapted from `New.Variety.exists_isReductionMod_tensor_wittOfMaxIdeal` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

open TensorProduct

namespace WittVector

variable (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] [PerfectRing B p]

/-- Let `B` be a perfect ring of characteristic `p` and `I` a radical ideal of `B` that is flat
over `B`. If `p` is regular on a `W(B)`-module `M`, then it is regular on `M ⊗[W(B)] W(I)`. -/
theorem isSMulRegular_p_tensor_ideal (I : Ideal B) (hI : I.IsRadical) [Module.Flat B I]
    {M : Type*} [AddCommGroup M] [Module (WittVector p B) M] (hM : IsSMulRegular M p) :
    IsSMulRegular (M ⊗[WittVector p B] ideal p I) p := by
  -- `W(B)` acts on `B` through the zeroth coordinate.
  let _ : Algebra (WittVector p B) B := (constantCoeff : WittVector p B →+* B).toAlgebra
  have hB : algebraMap (WittVector p B) B = constantCoeff := rfl
  have hreg : IsSMulRegular (ideal p I) (p : WittVector p B) :=
    (isRegular_natCast (p := p) (R := B)).left.isSMulRegular.submodule (ideal p I)
  have hpW : (fun x : WittVector p B ↦ (p : WittVector p B) • x) = (p • ·) :=
    funext fun x ↦ Nat.cast_smul_eq_nsmul _ p x
  obtain ⟨hsurj, hexact⟩ := (TauCeti.isSMulReductionMod_iff _ _).1
    (isSMulReductionMod_idealConstantCoeffLinearMap p (surjective_frobenius B p) hI hB)
  rw [← TauCeti.isSMulRegular_natCast_iff (R := WittVector p B)] at hM ⊢
  refine hreg.tensorProduct_of_flat_quotient (O := B) ?_ ?_ hexact hsurj hM
  · rw [hpW, hB]
    exact exact_nsmul_constantCoeff p (surjective_frobenius B p)
  · rw [hB]
    exact constantCoeff_surjective p

/-- Let `I` be a radical flat ideal of `B` and `A` a perfect flat `B`-algebra. If `p` is regular on
a `W(B)`-module `M`, then it is regular on `(M ⊗[W(B)] W(I)) ⊗[W(B)] W(A)`. -/
theorem isSMulRegular_p_tensor_ideal_tensor (I : Ideal B) (hI : I.IsRadical) [Module.Flat B I]
    {A : Type*} [CommRing A] [PerfectRing A p] [Algebra B A] [Module.Flat B A]
    [Algebra (WittVector p B) (WittVector p A)]
    (hA : algebraMap (WittVector p B) (WittVector p A) = map (algebraMap B A))
    {M : Type*} [AddCommGroup M] [Module (WittVector p B) M] (hM : IsSMulRegular M p) :
    IsSMulRegular ((M ⊗[WittVector p B] ideal p I) ⊗[WittVector p B] WittVector p A) p :=
  isSMulRegular_p_tensor p hA (isSMulRegular_p_tensor_ideal p I hI hM)

end WittVector
