/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.LocalRing.HilbertSamuel
public import TauCeti.RingTheory.MvPolynomial.LocalOrder
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.MvPolynomial.Ideal.Point

/-!
# The Hilbert–Samuel function at a rational point in Taylor jets

Let `I` be an ideal of polynomials over a field `K` and `x` a rational point of affine space.
The Hilbert–Samuel function of `I` at `x` is that of the extension of `I` to the local ring of
affine space at `x`, measured by lengths over that local ring. Since the residue field there is
`K`, these lengths are dimensions over `K`; since the quotient by `I + 𝔪_x ^ (n + 1)` is already
local, nothing is lost by localizing; and the Taylor shift at `x` moves `𝔪_x` to the ideal of the
origin. Hence the value at `n` is `dim_K K[X] ⧸ (I(X + x) + (X) ^ (n + 1))`, the codimension of `I`
in Taylor jets of degree `n` at `x`
(`Ideal.localQuotientHilbertSamuel_map_algebraMap_atPrime_pointToPoint`). By
`Ideal.finrank_jetQuotient_add_finrank_jetImage`, it is the number of monomials of degree at most
`n` minus the rank at `x` of the degree-`n` Samuel matrix of any generators of `I`. This turns
comparisons of Hilbert–Samuel functions at different points into rank conditions on Samuel
matrices.

## References

* Edward Bierstone and Pierre D. Milman, *Canonical desingularization in characteristic zero by
  blowing up the maximum strata of a local invariant*, Invent. Math. 128 (1997), 207–302,
  Remarks 1.3, pp. 213–214, and Remarks 9.1, p. 275.
-/

public section

namespace Ideal

open MvPolynomial

variable {σ K : Type*} [Field K]

open IsLocalRing in
/-- **The Hilbert–Samuel function at a rational point in Taylor jets.** Let `I` be an ideal of
polynomials over a field `K` and `x` a rational point. The Hilbert–Samuel function of `I` in the
local ring of affine space at `x` takes at `n` the value `dim_K K[X] ⧸ (I(X + x) + (X)^(n + 1))`,
the codimension of `I` in Taylor jets of degree `n` at `x`. -/
theorem localQuotientHilbertSamuel_map_algebraMap_atPrime_pointToPoint [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (x : σ → K) (n : ℕ) :
    (I.map (algebraMap (MvPolynomial σ K)
      (Localization.AtPrime (pointToPoint (k := K) x).asIdeal))).localQuotientHilbertSamuel n =
      Module.finrank K (MvPolynomial σ K ⧸
        ((I.map (taylor x) ⊔ idealOfVars σ K ^ (n + 1)).restrictScalars K)) := by
  set p := (pointToPoint (k := K) x).asIdeal with hp
  have : p.IsMaximal := by rw [hp, pointToPoint_asIdeal]; infer_instance
  set B := Localization.AtPrime p
  -- The residue field of `B` is `K`, since `p` is the kernel of evaluation at `x`.
  have hker : RingHom.ker (aeval (R := K) x) = p := by
    rw [hp, pointToPoint_asIdeal, vanishingIdeal_singleton_eq_ker_eval, ← coe_aeval_eq_eval,
      RingHom.ker_coe_toRingHom]
  have hres : Module.finrank K (IsLocalRing.ResidueField B) = 1 := by
    let e : K ≃ₐ[K] IsLocalRing.ResidueField B :=
      ((Ideal.quotientKerAlgEquivOfRightInverse (f := aeval (R := K) x)
        (g := algebraMap K (MvPolynomial σ K)) fun r ↦ by simp).symm.trans
        (Ideal.quotientEquivAlgOfEq K hker)).trans
        ((IsLocalization.AtPrime.equivQuotMaximalIdeal p B).restrictScalars K)
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
  -- Modulo `𝔪 ^ (n + 1)`, the local ring `B` is the polynomial ring modulo `p ^ (n + 1)`.
  let e₀ := IsLocalization.AtPrime.equivQuotMaximalIdealPow p B (n + 1)
  have hmap : (I.map (algebraMap _ B)).map (Ideal.Quotient.mkₐ (MvPolynomial σ K)
      (maximalIdeal B ^ (n + 1))) =
      (I.map (Ideal.Quotient.mkₐ (MvPolynomial σ K) (p ^ (n + 1)))).map (e₀ : _ →+* _) := by
    rw [← Ideal.map_coe (Ideal.Quotient.mkₐ _ _), ← Ideal.map_coe (Ideal.Quotient.mkₐ _ _),
      Ideal.map_map, Ideal.map_map]
    exact congrArg (fun g ↦ I.map g) (RingHom.ext fun f ↦ by simp [e₀])
  let e : (MvPolynomial σ K ⧸ (p ^ (n + 1) ⊔ I)) ≃ₐ[MvPolynomial σ K]
      (B ⧸ (maximalIdeal B ^ (n + 1) ⊔ I.map (algebraMap _ B))) :=
    (DoubleQuot.quotQuotEquivQuotSupₐ _ _ _).symm.trans
      ((Ideal.quotientEquivAlg _ _ e₀ hmap).trans (DoubleQuot.quotQuotEquivQuotSupₐ _ _ _))
  -- The Taylor shift at `x` carries `p` to the ideal of the origin.
  let e' : (MvPolynomial σ K ⧸ (p ^ (n + 1) ⊔ I)) ≃ₐ[K]
      (MvPolynomial σ K ⧸ (I.map (taylor x) ⊔ idealOfVars σ K ^ (n + 1))) :=
    Ideal.quotientEquivAlg _ _ (taylorEquiv x) (by
      have ht : ((taylorEquiv x : MvPolynomial σ K ≃ₐ[K] _) : MvPolynomial σ K →+* _) =
          (taylor x : MvPolynomial σ K →+* MvPolynomial σ K) := RingHom.ext fun f ↦ by simp
      rw [ht, Ideal.map_coe, Ideal.map_sup, Ideal.map_pow, hp, pointToPoint_asIdeal,
        map_taylor_vanishingIdeal_singleton, sup_comm])
  have hfin := localQuotientHilbertSamuel_ne_top (I.map (algebraMap _ B)) n
  have hlen := TauCeti.finrank_eq_length_mul_finrank_residueField K B
    (B ⧸ (I.map (algebraMap _ B) ⊔ maximalIdeal B ^ (n + 1)))
  rw [hres, mul_one] at hlen
  rw [← ENat.natCast_toNat hfin, localQuotientHilbertSamuel_def, ← hlen, sup_comm,
    ← (e.restrictScalars K).toLinearEquiv.finrank_eq, e'.toLinearEquiv.finrank_eq,
    (Submodule.Quotient.restrictScalarsEquiv K _).finrank_eq]

end Ideal
