/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.WittVector.BaseChange
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.Regular.TensorProduct
import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.Units
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Regularity of the prime after tensoring with Witt vectors

Let `A` be a perfect ring of characteristic `p`, `B` a perfect `A`-algebra and `M` a
`W(A)`-module on which `p` is regular. This file shows that `p` stays regular on `M ⊗[W(A)] W(B)` in
two situations.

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
  [CommRing B] [PerfectRing B p] [Algebra A B]
  [Algebra (WittVector p A) (WittVector p B)]

/-- Tensoring with the Witt vectors of a perfect flat algebra preserves regularity of `p`. -/
theorem isSMulRegular_p_tensor [Module.Flat A B] {M : Type*} [AddCommGroup M]
    [Module (WittVector p A) M]
    (hB : algebraMap (WittVector p A) (WittVector p B) = WittVector.map (algebraMap A B))
    (hM : IsSMulRegular M p) : IsSMulRegular (M ⊗[WittVector p A] WittVector p B) p := by
  rcases subsingleton_or_nontrivial B with _ | _
  · have : Subsingleton (WittVector p B) := inferInstance
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  have : CharP B p := TauCeti.charP_of_ringHom_of_prime (algebraMap A B) p
  -- `W(A)` acts on `A` through the zeroth Witt coordinate, and on `B` through `A`.
  let : Algebra (WittVector p A) A := (constantCoeff : WittVector p A →+* A).toAlgebra
  let : Algebra (WittVector p A) B :=
    ((algebraMap A B).comp (constantCoeff : WittVector p A →+* A)).toAlgebra
  have : IsScalarTower (WittVector p A) A B := IsScalarTower.of_algebraMap_eq' rfl
  have hA : algebraMap (WittVector p A) A = constantCoeff := RingHom.algebraMap_toAlgebra _
  have hsmul (a : WittVector p A) (b : WittVector p B) : (a • b).coeff 0 = a • b.coeff 0 := by
    simp only [Algebra.smul_def, hB, mul_coeff_zero, map_coeff,
      IsScalarTower.algebraMap_apply (WittVector p A) A B, hA, constantCoeff_apply]
  have hWB : IsSMulRegular (WittVector p B) (p : WittVector p A) :=
    have := TauCeti.isReduced_of_perfectRing B p
    isSMulRegular_p_of_isReduced (WittVector p A)
  have hpA : (fun x : WittVector p A ↦ (p : WittVector p A) • x) = (p • ·) :=
    funext fun x ↦ Nat.cast_smul_eq_nsmul _ p x
  obtain ⟨hsurj, hexact⟩ := (TauCeti.isSMulReductionMod_iff _ _).1
    (isSMulReductionMod_constantCoeffLinearMap (R := WittVector p A) p hsmul
      (surjective_frobenius B p))
  rw [← TauCeti.isSMulRegular_natCast_iff (R := WittVector p A)] at hM ⊢
  refine hWB.tensorProduct_of_flat_quotient (O := A) (f := constantCoeffLinearMap p hsmul)
    ?_ ?_ hexact hsurj hM
  · rw [hpA, hA]
    exact exact_nsmul_constantCoeff p (surjective_frobenius A p)
  · rw [hA]
    exact constantCoeff_surjective p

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
