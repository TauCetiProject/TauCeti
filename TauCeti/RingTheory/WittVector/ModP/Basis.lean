/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.ModP.ModifiedVerschiebung
public import TauCeti.RingTheory.WittVector.ModP.ResidueCoefficient

import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Bases of Witt vectors modulo `p`

Let `k` be a perfect ring of characteristic `p`, and let `R` be a commutative ring in which `p` is
a nonzerodivisor, such that `R / p` is a `k`-algebra. Then `W_n(R) / p` is a `k`-algebra through the
residue coefficient map `ρ_n`. If `R / p` is free over `k`, with a basis given by the classes of
elements `β i` of `R`, then `W_n(R) / p` is free over `k`, with basis the elements `T^s([β i])` for
`s < n`, where `T(a) = [v] V(a)` is the modified Verschiebung of a unit `v` of `R`.

The proof is by induction on `n`. The sequence
`0 → W_n(R) / p → W_(n+1)(R) / p → R / p → 0`, given by `T` and the zeroth coordinate, is exact. The
zeroth coordinate is `k`-linear, and `T` is semilinear for the inverse of the Frobenius of `k`,
which is an automorphism because `k` is perfect.

If `R` is a `W(k)`-algebra with a basis over `W(k)`, then `R / p` is a `k`-algebra through
`WittVector.residueAlgebra`, with basis the reduction `WittVector.residueBasis` of that basis.

## Main definitions

* `TruncatedWittVector.modPBasis`: the basis `T^s([β i])` of `W_n(R) / p` over `k`.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  Proposition 3.1.5.
-/

public section

noncomputable section

open Module Submodule
open scoped nonZeroDivisors

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] [Algebra k (ModP R p)]

attribute [local instance] residueCoeffAlgebra

private theorem smul_def {n : ℕ} (x : k) (a : ModP (TruncatedWittVector p n R) p) :
    x • a = residueCoeffHom p R k n x * a := by
  rw [Algebra.smul_def, algebraMap_residueCoeffAlgebra]

/-- The zeroth coordinate `W_(n+1)(R) / p → R / p`, as a `k`-linear map. -/
private def constantCoeffModPₗ (n : ℕ) :
    ModP (TruncatedWittVector p (n + 1) R) p →ₗ[k] ModP R p where
  __ := constantCoeffModP n
  map_smul' x a := by
    simp [Algebra.smul_def, algebraMap_residueCoeffAlgebra]

private theorem coe_constantCoeffModPₗ (n : ℕ) :
    ⇑(constantCoeffModPₗ (p := p) (R := R) (k := k) n) = constantCoeffModP n :=
  (rfl)

/-- The modified Verschiebung is semilinear for the inverse of the Frobenius of `k`. -/
theorem smul_modifiedVerschiebung (v : R) {n : ℕ} (x : k)
    (a : ModP (TruncatedWittVector p n R) p) :
    x • modifiedVerschiebung v n a = modifiedVerschiebung v n (x ^ p • a) := by
  rw [smul_def, smul_def, mul_modifiedVerschiebung, map_frobenius_residueCoeffHom]

private theorem ringHomInvPair_frobeniusEquiv :
    RingHomInvPair (frobeniusEquiv k p : k →+* k) (frobeniusEquiv k p).symm :=
  .of_ringEquiv _

private theorem ringHomInvPair_frobeniusEquiv_symm :
    RingHomInvPair ((frobeniusEquiv k p).symm : k →+* k) (frobeniusEquiv k p) :=
  .of_ringEquiv_symm _

attribute [local instance] ringHomInvPair_frobeniusEquiv ringHomInvPair_frobeniusEquiv_symm

/-- The modified Verschiebung, as a semilinear map. -/
private def modifiedVerschiebungₛₗ (v : R) (n : ℕ) :
    ModP (TruncatedWittVector p n R) p →ₛₗ[((frobeniusEquiv k p).symm : k →+* k)]
      ModP (TruncatedWittVector p (n + 1) R) p where
  __ := modifiedVerschiebung v n
  map_smul' x a := by
    simp [smul_modifiedVerschiebung]

private theorem coe_modifiedVerschiebungₛₗ (v : R) (n : ℕ) :
    ⇑(modifiedVerschiebungₛₗ (p := p) (k := k) v n) = modifiedVerschiebung v n :=
  (rfl)

variable {ι : Type*}

variable (hp : (p : R) ∈ R⁰) {v : R} (hv : IsUnit v) (b : Basis ι k (ModP R p)) {β : ι → R}
  (hβ : ∀ i, Ideal.Quotient.mk _ (β i) = b i)

include hv in
private theorem ker_constantCoeffModPₗ (n : ℕ) :
    LinearMap.ker (constantCoeffModPₗ (p := p) (R := R) (k := k) n) =
      LinearMap.range (modifiedVerschiebungₛₗ (k := k) v n) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range, coe_constantCoeffModPₗ,
    coe_modifiedVerschiebungₛₗ, constantCoeffModP_eq_zero_iff_exists_modifiedVerschiebung hv]

/-- The modified Verschiebung, as a semilinear equivalence onto the kernel of the zeroth
coordinate. -/
private def modifiedVerschiebungEquivKer (n : ℕ) :
    ModP (TruncatedWittVector p n R) p ≃ₛₗ[((frobeniusEquiv k p).symm : k →+* k)]
      LinearMap.ker (constantCoeffModPₗ (p := p) (R := R) (k := k) n) :=
  (LinearEquiv.ofInjective (modifiedVerschiebungₛₗ v n) (by
    rw [coe_modifiedVerschiebungₛₗ]
    exact modifiedVerschiebung_injective hp hv n)).trans
      (LinearEquiv.ofEq _ _ (ker_constantCoeffModPₗ hv n).symm)

private theorem coe_modifiedVerschiebungEquivKer (n : ℕ)
    (a : ModP (TruncatedWittVector p n R) p) :
    (modifiedVerschiebungEquivKer (k := k) hp hv n a :
      ModP (TruncatedWittVector p (n + 1) R) p) = modifiedVerschiebung v n a := by
  rw [modifiedVerschiebungEquivKer, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply, coe_modifiedVerschiebungₛₗ]

/-- **A basis of `W_n(R) / p`.** Let `p` be a nonzerodivisor of `R`, let `v` be a unit of `R`, and
let the classes of the elements `β i` of `R` form a basis of `R / p` over `k`. Then the elements
`T^s([β i])` for `s < n`, where `T(a) = [v] V(a)`, form a basis of `W_n(R) / p` over `k`, which acts
through the residue coefficient map. -/
def modPBasis : (n : ℕ) → Basis (Fin n × ι) k (ModP (TruncatedWittVector p n R) p)
  | 0 => .empty _
  | n + 1 =>
    -- The image under `T` of the basis in length `n`, followed by the lifts `[β i]` of `b`.
    (Basis.ofExactLift (Submodule.subtype_injective _)
      (LinearMap.exact_subtype_ker_map (constantCoeffModPₗ n))
      ((modPBasis n).mapₛₗ (modifiedVerschiebungEquivKer hp hv n)) b
      (fun i ↦ Ideal.Quotient.mk _ (teichmuller p (n + 1) (β i)))
      (fun i ↦ by simp [coe_constantCoeffModPₗ, hβ])).reindex
        (((Equiv.sumComm _ _).trans optionProdEquiv.symm).trans
          ((finSuccEquiv n).symm.prodCongr (.refl ι)))

@[simp]
theorem modPBasis_apply (n : ℕ) (s : Fin n) (i : ι) :
    modPBasis hp hv b hβ n (s, i) = ModP.map p (WittVector.truncate n)
      ((WittVector.modifiedVerschiebung v)^[s]
        (Ideal.Quotient.mk _ (WittVector.teichmuller p (β i)))) := by
  induction n with
  | zero => exact s.elim0
  | succ n ih =>
    cases s using Fin.cases with
    | zero => simp [modPBasis]
    | succ s =>
      simp [modPBasis, coe_modifiedVerschiebungEquivKer, ih, Function.iterate_succ_apply',
        -Function.iterate_succ]

end TruncatedWittVector
