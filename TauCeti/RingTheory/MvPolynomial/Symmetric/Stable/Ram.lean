/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Ram
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Map

/-!
# Ram's deformed power sums as symmetric functions

Ram's symmetric polynomials `q_m` (`TauCeti.ramPsum`) and their products `q_μ = ∏ᵢ q_(μᵢ)`
(`TauCeti.ramPsumPart`) are stable: setting the last variable to zero turns `q_m` in `d + 1`
variables into `q_m` in `d` variables. So they define symmetric functions in the ring `Λ_R`, for
every commutative ring `R` and every parameter `Q ∈ R`. At `Q = 1` they are the power sums `p_m`
(for `m ≠ 0`) and the power-sum products `p_μ`.

At `Q = q ^ 2`, with `q` a unit of `R`, the Hall pairing of `q_μ` with the Schur function `s_λ` is
the value of the character of the Specht module `S^λ` of the type-A Hecke algebra on the cycle-block
element `ζ_μ` (`TauCeti.TypeAHeckeAlgebra.stableHallInner_stableRamPsumPart_stableSchur`). On a
split semisimple fibre this is the irreducible character of shape `λ`.

## Main definitions

* `TauCeti.stableRamPsum R Q m`: the symmetric function `q_m`, of degree `m`.
* `TauCeti.stableRamPsumPart R Q μ`: the symmetric function `q_μ` of a partition `μ` of `n`.

## Main results

* `TauCeti.aeval_snoc_zero_ramPsum`, `TauCeti.aeval_snoc_zero_ramPsumPart`: stability.
* `TauCeti.stableRamPsum_zero_right`, `TauCeti.stableRamPsum_one_right`: `q_0 = 0` and `q_1 = p_1`.
* `TauCeti.stableRamPsum_one_left`, `TauCeti.stableRamPsumPart_one_left`: at `Q = 1`, `q_m = p_m`
  and `q_μ = p_μ`.
* `TauCeti.SymmetricFunction.of_stableRamPsumPart`: `q_μ = q_(μ₁) q_(μ₂) ⋯` in `Λ_R`.

## References

* A. Ram, *A Frobenius formula for the characters of the Hecke algebras*, Invent. Math. 106
  (1991), 461–488.
-/

public section

namespace TauCeti

open MvPolynomial

variable (R : Type*) [CommRing R]

/-- **Stability of Ram's deformed power sums**: setting the last of `d + 1` variables to zero
turns `q_m` in `d + 1` variables into `q_m` in `d` variables.

Not a `simp` lemma, for the reason recorded at `TauCeti.aeval_snoc_zero_stableSymmetricProj`. -/
theorem aeval_snoc_zero_ramPsum (d : ℕ) (Q : R) (m : ℕ) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (ramPsum (Fin (d + 1)) R Q m) =
      ramPsum (Fin d) R Q m := by
  simp only [ramPsum_def, map_sum, map_mul (aeval _), aeval_snoc_zero_esymm,
    aeval_snoc_zero_hsymm, algHom_C, algebraMap_eq]

/-- **Stability of the products `q_μ`**: setting the last of `d + 1` variables to zero turns `q_μ`
in `d + 1` variables into `q_μ` in `d` variables.

Not a `simp` lemma, for the reason recorded at `TauCeti.aeval_snoc_zero_stableSymmetricProj`. -/
theorem aeval_snoc_zero_ramPsumPart (d : ℕ) (Q : R) {n : ℕ} (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (ramPsumPart (Fin (d + 1)) R Q μ) =
      ramPsumPart (Fin d) R Q μ := by
  simp only [ramPsumPart_def, map_multiset_prod, Multiset.map_map, Function.comp_def,
    aeval_snoc_zero_ramPsum]

/-- **Ram's deformed power sum** `q_m` as a symmetric function of degree `m`: the compatible family
of the polynomials `TauCeti.ramPsum`. -/
noncomputable def stableRamPsum (Q : R) (m : ℕ) : stableSymmetricSubmodule R m :=
  ⟨fun d => ⟨ramPsum (Fin d) R Q m, mem_symmetricHomogeneousSubmodule.mpr
      ⟨ramPsum_isSymmetric _ R Q m, isHomogeneous_ramPsum _ R Q m⟩⟩,
    mem_stableSymmetricSubmodule.mpr fun d => aeval_snoc_zero_ramPsum R d Q m⟩

/-- The symmetric function `q_m`, read in `d` variables, is the polynomial `q_m`. -/
@[simp]
theorem coe_stableSymmetricProj_stableRamPsum (Q : R) (m d : ℕ) :
    (stableSymmetricProj R m d (stableRamPsum R Q m) : MvPolynomial (Fin d) R) =
      ramPsum (Fin d) R Q m := by
  rw [stableRamPsum, stableSymmetricProj_mk]

/-- The product `q_μ = q_(μ₁) q_(μ₂) ⋯` of Ram's deformed power sums over the parts of a partition
`μ` of `n`, as a symmetric function of degree `n`: the compatible family of the polynomials
`TauCeti.ramPsumPart`. -/
noncomputable def stableRamPsumPart (Q : R) {n : ℕ} (μ : n.Partition) :
    stableSymmetricSubmodule R n :=
  ⟨fun d => ⟨ramPsumPart (Fin d) R Q μ, ramPsumPart_mem_symmetricHomogeneousSubmodule _ R Q μ⟩,
    mem_stableSymmetricSubmodule.mpr fun d => aeval_snoc_zero_ramPsumPart R d Q μ⟩

/-- The symmetric function `q_μ`, read in `d` variables, is the polynomial `q_μ`. -/
@[simp]
theorem coe_stableSymmetricProj_stableRamPsumPart (Q : R) {n : ℕ} (μ : n.Partition) (d : ℕ) :
    (stableSymmetricProj R n d (stableRamPsumPart R Q μ) : MvPolynomial (Fin d) R) =
      ramPsumPart (Fin d) R Q μ := by
  rw [stableRamPsumPart, stableSymmetricProj_mk]

/-- The symmetric function `q_0` vanishes. -/
@[simp]
theorem stableRamPsum_zero_right (Q : R) : stableRamPsum R Q 0 = 0 :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- The symmetric function `q_1` is the power sum `p_1`, at every parameter `Q`. -/
@[simp]
theorem stableRamPsum_one_right (Q : R) : stableRamPsum R Q 1 = stablePsum R one_ne_zero :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- At `Q = 1` the symmetric function `q_m`, `m ≠ 0`, is the power sum `p_m`. -/
theorem stableRamPsum_one_left {m : ℕ} (hm : m ≠ 0) : stableRamPsum R 1 m = stablePsum R hm :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp [ramPsum_one_left hm]

/-- At `Q = 1` the symmetric function `q_μ` is the power-sum product `p_μ`. -/
@[simp]
theorem stableRamPsumPart_one_left {n : ℕ} (μ : n.Partition) :
    stableRamPsumPart R 1 μ = stablePsumPart R μ :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

variable {R} in
/-- Changing coefficients along `f` carries `q_m` at the parameter `Q` to `q_m` at `f Q`. -/
@[simp]
theorem stableSymmetricMap_stableRamPsum {S : Type*} [CommRing S] (f : R →+* S) (Q : R) (m : ℕ) :
    stableSymmetricMap f m (stableRamPsum R Q m) = stableRamPsum S (f Q) m :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

variable {R} in
/-- Changing coefficients along `f` carries `q_μ` at the parameter `Q` to `q_μ` at `f Q`. -/
@[simp]
theorem stableSymmetricMap_stableRamPsumPart {S : Type*} [CommRing S] (f : R →+* S) (Q : R)
    {n : ℕ} (μ : n.Partition) :
    stableSymmetricMap f n (stableRamPsumPart R Q μ) = stableRamPsumPart S (f Q) μ :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- **The symmetric function `q_μ` is the product of the `q_(μᵢ)`** in the ring of symmetric
functions. -/
theorem SymmetricFunction.of_stableRamPsumPart (Q : R) {n : ℕ} (μ : n.Partition) :
    DirectSum.of _ n (stableRamPsumPart R Q μ) =
      (μ.parts.map fun i =>
        (DirectSum.of _ i (stableRamPsum R Q i) : SymmetricFunction R)).prod := by
  refine ext_specialization fun d => ?_
  rw [specialization_of, coe_stableSymmetricProj_stableRamPsumPart, map_multiset_prod,
    Multiset.map_map, ramPsumPart_def]
  simp only [Function.comp_def, specialization_of, coe_stableSymmetricProj_stableRamPsum]

end TauCeti
