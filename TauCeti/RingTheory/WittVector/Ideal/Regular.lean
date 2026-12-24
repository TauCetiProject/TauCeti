/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Tensor.Regular
public import TauCeti.RingTheory.WittVector.Ideal.Reduction
public import TauCeti.Algebra.Regular.SMul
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

* `WittVector.idealConstantCoeffLinearMap`: the zeroth coordinate `W(I) → I` as a `W(B)`-linear
  map.
* `WittVector.isSMulReductionMod_idealConstantCoeffLinearMap`: it is a reduction modulo `p`.
* `WittVector.isSMulRegular_p_tensor_ideal`: regularity of `p` on `M ⊗ W(I)`.

## Provenance

Adapted from `New.Variety.exists_isReductionMod_wittOfMaxIdeal` and
`New.Variety.exists_isReductionMod_tensor_wittOfMaxIdeal` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

open TensorProduct

namespace WittVector

variable (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B]
variable [Algebra (WittVector p B) B]

/-- The zeroth Witt coordinate on a Witt ideal as a linear map for
`W(B) → B` given by the zeroth coordinate. -/
@[expose]
def idealConstantCoeffLinearMap (I : Ideal B)
    (hB : algebraMap (WittVector p B) B = constantCoeff) :
    ideal p I →ₗ[WittVector p B] I where
  toFun := idealConstantCoeff p I
  map_add' := map_add (idealConstantCoeff p I)
  map_smul' a x := by
    apply Subtype.ext
    change (idealConstantCoeff p I (a • x)).val = (a • idealConstantCoeff p I x).val
    rw [← algebraMap_smul B a (idealConstantCoeff p I x), idealConstantCoeff_apply,
      SetLike.val_smul, SetLike.val_smul, idealConstantCoeff_apply,
      smul_eq_mul, smul_eq_mul, hB]
    exact map_mul constantCoeff a x.val

@[simp]
theorem idealConstantCoeffLinearMap_apply (I : Ideal B)
    (hB : algebraMap (WittVector p B) B = constantCoeff) (x : ideal p I) :
    idealConstantCoeffLinearMap p I hB x = idealConstantCoeff p I x :=
  rfl

variable [CharP B p] [PerfectRing B p]

/-- On the Witt ideal of a radical ideal, the zeroth coordinate is a reduction modulo `p`: it is
onto `I`, and its kernel is `p` times the Witt ideal. -/
theorem isSMulReductionMod_idealConstantCoeffLinearMap {I : Ideal B} (hI : I.IsRadical)
    (hB : algebraMap (WittVector p B) B = constantCoeff) :
    TauCeti.IsSMulReductionMod (p : WittVector p B) (idealConstantCoeffLinearMap p I hB) := by
  refine (TauCeti.isSMulReductionMod_iff _ _).2 ⟨idealConstantCoeff_surjective p I, fun x ↦ ?_⟩
  have hpI : (fun y : ideal p I ↦ (p : WittVector p B) • y) = (p • ·) :=
    funext fun y ↦ Nat.cast_smul_eq_nsmul _ p y
  rw [hpI, idealConstantCoeffLinearMap_apply]
  exact (idealConstantCoeff_eq_zero_iff p hI x).trans Set.mem_range.symm

/-- Tensoring a module with a Witt ideal preserves regularity of the prime when the corresponding
radical ideal in the residue ring is flat. -/
theorem isSMulRegular_p_tensor_ideal (I : Ideal B) (hI : I.IsRadical) [Module.Flat B I]
    (hB : algebraMap (WittVector p B) B = constantCoeff)
    {M : Type*} [AddCommGroup M] [Module (WittVector p B) M] (hM : IsSMulRegular M p) :
    IsSMulRegular (M ⊗[WittVector p B] ideal p I) p := by
  have hreg : IsSMulRegular (ideal p I) (p : WittVector p B) :=
    (isRegular_natCast (p := p) (R := B)).left.isSMulRegular.submodule (ideal p I)
  have hpW : (fun x : WittVector p B ↦ (p : WittVector p B) • x) = (p • ·) :=
    funext fun x ↦ Nat.cast_smul_eq_nsmul _ p x
  obtain ⟨hsurj, hexact⟩ :=
    (TauCeti.isSMulReductionMod_iff _ _).1 (isSMulReductionMod_idealConstantCoeffLinearMap p hI hB)
  rw [← TauCeti.isSMulRegular_natCast_iff (R := WittVector p B)] at hM ⊢
  refine hreg.tensorProduct_of_flat_quotient (O := B) ?_ ?_ hexact hsurj hM
  · rw [hpW, hB]
    exact exact_nsmul_constantCoeff p (surjective_frobenius B p)
  · rw [hB]
    exact constantCoeff_surjective p

end WittVector
