/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RingTheory.GradedAlgebra.DirectSum
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Scaling the power sums of the symmetric functions

Let `R` be a `ℚ`-algebra. The power sums `p₁, p₂, …` are free polynomial generators of the ring
`Λ_R` of symmetric functions (`TauCeti.SymmetricFunction.psumAlgEquiv`), so a weight `c : ℕ → R`
on the part sizes determines the algebra endomorphism `TauCeti.SymmetricFunction.psumScale c` of
`Λ_R` with `pᵣ ↦ c(r) pᵣ` for `r ≥ 1`. On the power-sum product of a partition `μ` it is
`p_μ ↦ (∏ᵢ c(μᵢ)) p_μ`, scaling for weight `c` composes with scaling for weight `c'` to scaling
for weight `c * c'`, and the weight `r ↦ (-1)^(r + 1)` gives the involution `ω`.

In plethystic notation `psumScale c` is the substitution `f ↦ f[X·φ]` of
`TauCeti.SymmetricFunction.mulAlphabet` for the specialization `φ` with `φ(pᵣ) = c(r)`
(`TauCeti.SymmetricFunction.toConv_psumScale`, proved in the file of `mulAlphabet`). For instance
the weight `r ↦ (1 - qʳ)/(1 - tʳ)` gives `f ↦ f[X(1 - q)/(1 - t)]`, which enters Macdonald's
endomorphism `ω_(q,t)`.

## Main definitions

* `TauCeti.SymmetricFunction.psumScale c`: the algebra endomorphism `pᵣ ↦ c(r) pᵣ` of `Λ_R`.

## Main results

* `TauCeti.SymmetricFunction.psumScale_of_stablePsum`,
  `TauCeti.SymmetricFunction.psumScale_of_stablePsumPart`,
  `TauCeti.SymmetricFunction.psumScale_psumPartBasis`: `pᵣ ↦ c(r) pᵣ` and
  `p_μ ↦ (∏ᵢ c(μᵢ)) p_μ`.
* `TauCeti.SymmetricFunction.psumScale_of_apply`: scaling the power sums commutes with taking
  homogeneous components, and so preserves degrees.
* `TauCeti.SymmetricFunction.psumScale_comp_psumScale`: scaling by `c'` and then by `c` is
  scaling by `c * c'`.
* `TauCeti.SymmetricFunction.psumScale_congr`, `TauCeti.SymmetricFunction.psumScale_one`: the
  scaling depends only on the weights of positive part sizes, and the weight `1` gives the
  identity.
* `TauCeti.SymmetricFunction.psumScale_neg_one_pow`: the weight `r ↦ (-1)^(r + 1)` gives `ω`.
* `TauCeti.SymmetricFunction.map_psumScale`: scaling the power sums commutes with changing the
  coefficients.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, (2.12): the power sums are free generators of `Λ_ℚ`; Chapter VI, Section 2: the
  endomorphisms of `Λ` scaling each power sum `pᵣ`.
-/

public section

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Scaling the power sums by a weight `c`**: the algebra endomorphism of `Λ_R` with
`pᵣ ↦ c(r) pᵣ` for `r ≥ 1` (`TauCeti.SymmetricFunction.psumScale_of_stablePsum`). It exists and is
unique because the power sums are free polynomial generators of `Λ_R` over the `ℚ`-algebra `R`. -/
noncomputable def psumScale (c : ℕ → R) : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  liftPsum R fun r => c (r + 1) • DirectSum.of _ (r + 1) (stablePsum R r.succ_ne_zero)

/-- `psumScale c` is the lift `TauCeti.SymmetricFunction.liftPsum` of the scaled power sums
`p_(r+1) ↦ c(r + 1) p_(r+1)`. -/
theorem psumScale_def (c : ℕ → R) :
    psumScale c =
      liftPsum R fun r => c (r + 1) • DirectSum.of _ (r + 1) (stablePsum R r.succ_ne_zero) :=
  (rfl)

/-- **The value on `pᵣ`**: `psumScale c` sends `pᵣ` to `c(r) pᵣ` for `r ≠ 0`. -/
@[simp]
theorem psumScale_of_stablePsum (c : ℕ → R) {r : ℕ} (hr : r ≠ 0) :
    psumScale c (DirectSum.of _ r (stablePsum R hr)) =
      c r • DirectSum.of _ r (stablePsum R hr) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  exact liftPsum_apply_of_stablePsum _ k

/-- **The value on `p_μ`**: `psumScale c` sends the power-sum product `p_μ` of a partition `μ` to
`(∏ᵢ c(μᵢ)) p_μ`. -/
@[simp]
theorem psumScale_of_stablePsumPart (c : ℕ → R) {n : ℕ} (μ : n.Partition) :
    psumScale c (DirectSum.of _ n (stablePsumPart R μ)) =
      (μ.parts.map c).prod • DirectSum.of _ n (stablePsumPart R μ) := by
  rw [of_stablePsumPart, map_multiset_prod, Multiset.map_pmap]
  simp only [psumScale_of_stablePsum, Algebra.smul_def, Multiset.pmap_eq_map_attach,
    Multiset.prod_map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def,
    Multiset.attach_map_val' _ fun i => algebraMap R (SymmetricFunction R) (c i)]

/-- **The value on the power-sum basis**: `psumScale c` sends the basis vector `p_μ` to
`(∏ᵢ c(μᵢ)) p_μ`. It is not a `simp` lemma, since `TauCeti.SymmetricFunction.psumPartBasis_apply`
rewrites its left side; the `simp` form is
`TauCeti.SymmetricFunction.psumScale_of_stablePsumPart`. -/
theorem psumScale_psumPartBasis (c : ℕ → R) (μ : Σ n : ℕ, n.Partition) :
    psumScale c (psumPartBasis R μ) = (μ.2.parts.map c).prod • psumPartBasis R μ := by
  simp

/-- **Scaling the power sums commutes with taking homogeneous components**: the scaling of the
component of `x` in degree `n` is the component in degree `n` of the scaling of `x`. -/
theorem psumScale_of_apply (c : ℕ → R) (n : ℕ) (x : SymmetricFunction R) :
    psumScale c (DirectSum.of _ n (x n)) = DirectSum.of _ n (psumScale c x n) := by
  classical
  -- `psumScale c` evaluates polynomials in the power sums at elements of the same degrees.
  have h : (psumScale c).comp (psumAlgHom R) = MvPolynomial.aeval fun r =>
      c (r + 1) • DirectSum.of _ (r + 1) (stablePsum R r.succ_ne_zero) :=
    MvPolynomial.algHom_ext fun r => by simp
  obtain ⟨p, rfl⟩ := psumAlgHom_surjective R x
  rw [← psumAlgHom_weightedHomogeneousComponent, ← AlgHom.comp_apply, ← AlgHom.comp_apply, h,
    MvPolynomial.aeval_weightedHomogeneousComponent
      (DirectSum.summand R fun k => stableSymmetricSubmodule R k)
      (fun r => Submodule.smul_mem _ _ (DirectSum.of_mem_summand (r + 1) _)),
    DirectSum.coe_decompose_summand]

/-- **Scalings compose by multiplying the weights**: scaling by `c'` and then by `c` is scaling by
`c * c'`. -/
@[simp]
theorem psumScale_comp_psumScale (c c' : ℕ → R) :
    (psumScale c).comp (psumScale c') = psumScale (c * c') :=
  algHom_ext_of_stablePsum fun r => by
    simpa [mul_smul] using smul_comm (c' (r + 1)) (c (r + 1)) _

/-- **Scalings compose by multiplying the weights**, applied to an element. -/
@[simp]
theorem psumScale_psumScale (c c' : ℕ → R) (x : SymmetricFunction R) :
    psumScale c (psumScale c' x) = psumScale (c * c') x :=
  DFunLike.congr_fun (psumScale_comp_psumScale c c') x

/-- **The scaling depends only on the weights of positive part sizes**: there is no power sum
`p₀`, so the value `c 0` is never used. -/
theorem psumScale_congr {c c' : ℕ → R} (h : ∀ r, 0 < r → c r = c' r) :
    psumScale c = psumScale c' :=
  algHom_ext_of_stablePsum fun r => by simp [h (r + 1) r.succ_pos]

/-- **Scaling by the weight `1` is the identity.** -/
@[simp]
theorem psumScale_one : psumScale (fun _ => (1 : R)) = AlgHom.id R _ :=
  algHom_ext_of_stablePsum fun r => by simp

/-- **The involution `ω` scales the power sums by signs**: it is the scaling by the weight
`r ↦ (-1)^(r + 1)`, since `ω(pᵣ) = (-1)^(r + 1) pᵣ`. -/
theorem psumScale_neg_one_pow :
    psumScale (fun r => (-1 : R) ^ (r + 1)) = (omega R).toAlgHom :=
  algHom_ext_of_stablePsum fun r => by simp [omega_of_stablePsum, Algebra.smul_def]

/-- **Changing coefficients commutes with scaling the power sums**: along a ring homomorphism
`f : R →+* S`, the weight `c` is carried to the weight `r ↦ f (c r)`. -/
@[simp]
theorem map_psumScale {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (c : ℕ → R)
    (x : SymmetricFunction R) :
    map f (psumScale c x) = psumScale (fun r => f (c r)) (map f x) := by
  obtain ⟨p, rfl⟩ := psumAlgHom_surjective R x
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algHom_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p r hp => simp [hp, SymmetricFunction.map_smul]

end TauCeti.SymmetricFunction
