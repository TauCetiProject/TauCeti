/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.AlgHom
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Omega
import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization

/-!
# The involution `ω` in finitely many variables

Let `R` be a commutative ring and `σ` a finite alphabet of `d` letters. The symmetric polynomials
in `σ` are the polynomial ring `R[e₁, …, e_d]`, so there is a unique `R`-algebra endomorphism `ω_d`
of `MvPolynomial.symmetricSubalgebra σ R` with `ω_d(e_k) = h_k` for `1 ≤ k ≤ d`. Since the
`h₁, …, h_d` are free generators as well, `ω_d` is an automorphism, `TauCeti.finiteOmega`.

The involution `ω` of the ring of symmetric functions, `TauCeti.SymmetricFunction.omega`, agrees
with `ω_d` in degrees at most `d`: for `f` homogeneous of degree `n ≤ d`, the specialization of
`ω(f)` to `d` variables is `ω_d` of the specialization of `f`. Both sides are values at `f` of
algebra homomorphisms, and `f` is a polynomial in `e₁, …, eₙ`, on which they agree. The values of
`ω_d` on `h_k`, on the power sums `p_k` and on their products `p_μ` are read off from those of `ω`;
the values on the products `e_μ` and `h_μ` follow by multiplicativity.

The bound `k ≤ d` cannot be dropped: `e_k = 0` for `k > d`, while `ω_d(h_k) ≠ 0` for every `k` when
`d ≥ 1` and `R` is nontrivial.

## Main definitions

* `TauCeti.finiteOmega σ R`: the involution `ω_d` of the symmetric polynomials in the alphabet `σ`,
  as an algebra automorphism.

## Main results

* `TauCeti.finiteOmega_symmetricEsymm`, `TauCeti.finiteOmega_symmetricHsymm`: `ω_d(e_k) = h_k` and
  `ω_d(h_k) = e_k` for `k ≤ d`; `TauCeti.finiteOmega_symmetricHsymm_eq_iff`: the second holds only
  for these `k` when `d ≥ 1` and `R` is nontrivial.
* `TauCeti.finiteOmega_finiteOmega`, `TauCeti.finiteOmega_symm`: `ω_d` is an involution.
* `TauCeti.finiteOmega_psum`: `ω_d(p_k) = (-1)^(k + 1) p_k` for `1 ≤ k ≤ d`.
* `TauCeti.finiteOmega_esymmPart`, `TauCeti.finiteOmega_hsymmPart`,
  `TauCeti.finiteOmega_psumPart`: `ω_d(e_μ) = h_μ`, `ω_d(h_μ) = e_μ` and
  `ω_d(p_μ) = (-1)^(n - ℓ(μ)) p_μ` for a partition `μ` of `n` with all parts at most `d`.
* `TauCeti.finiteOmega_specialization`: `ω_d` and `ω` commute with the specialization to `d`
  variables in degrees at most `d`.
* `TauCeti.finiteOmega_renameSymmetricSubalgebra`, `TauCeti.map_finiteOmega`: `ω_d` commutes with
  renaming the variables and with changing the coefficients.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter I, Section 2.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, Remark 2.3.9.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999,
  Proposition 7.8.2.
* C. Defant, `AxiomMath/EnumerativeCombinatorics`, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`
  (Apache-2.0), files `EnumerativeCombinatorics/SymmetricFunction/FiniteVariables/OmegaFin.lean` and
  `OmegaFinPowerSum.lean`. The statements for `σ = Fin d` follow `omegaFin_esymm`, `omegaFin_hsymm`,
  `omegaFin_comp_omegaFin`, `omegaFin_esymmPart_eq`, `omegaFin_psumSymm` and
  `omegaFin_prod_psumSymm` there; the values on `h_k` and on the power sums are proved differently,
  by comparison with `ω`.
-/

public section

namespace TauCeti

open MvPolynomial

variable (σ R : Type*) [Fintype σ] [DecidableEq σ] [CommRing R]

/-- **The involution `ω_d` of the symmetric polynomials in `d` variables**, where `d` is the number
of elements of `σ`: the algebra automorphism with `ω_d(e_k) = h_k` for `1 ≤ k ≤ d`. For
`k > d` this fails when `d ≥ 1` and `R` is nontrivial, since then `e_k = 0` and `h_k ≠ 0`. -/
noncomputable def finiteOmega : symmetricSubalgebra σ R ≃ₐ[R] symmetricSubalgebra σ R :=
  (MvPolynomial.esymmAlgEquiv σ R rfl).symm.trans (hsymmAlgEquiv σ R rfl)

variable {σ R}

/-- `ω_d(p)` is obtained by writing `p` as a polynomial in `e₁, …, e_d` and substituting
`h₁, …, h_d`. -/
theorem finiteOmega_apply (p : symmetricSubalgebra σ R) :
    finiteOmega σ R p = hsymmAlgHom σ R _ ((MvPolynomial.esymmAlgEquiv σ R rfl).symm p) := by
  rw [finiteOmega, AlgEquiv.trans_apply, hsymmAlgEquiv_apply]

/-- **`ω_d(e_k) = h_k` for `k ≤ d`.** -/
@[simp]
theorem finiteOmega_symmetricEsymm {k : ℕ} (hk : k ≤ Fintype.card σ) :
    finiteOmega σ R (symmetricEsymm σ R k) = symmetricHsymm σ R k := by
  obtain _ | r := k
  · have he : symmetricEsymm σ R 0 = 1 := Subtype.ext (by simp)
    have hh : symmetricHsymm σ R 0 = 1 := Subtype.ext (by simp)
    rw [he, hh, map_one]
  · have he : symmetricEsymm σ R (r + 1) = MvPolynomial.esymmAlgEquiv σ R rfl (X ⟨r, hk⟩) := by
      rw [MvPolynomial.esymmAlgEquiv_apply, esymmAlgHom_X]
    rw [he, finiteOmega_apply, AlgEquiv.symm_apply_apply]
    exact Subtype.ext (by simp)

/-! ### Comparison with the involution of the symmetric functions -/

section Comparison

variable {d : ℕ} (e : Fin d ≃ σ)

/-- The specialization of the symmetric functions to an alphabet numbered by `e`, with values in
the subalgebra of symmetric polynomials. -/
private noncomputable def toSymmetricSubalgebra :
    SymmetricFunction R →ₐ[R] symmetricSubalgebra σ R :=
  (renameSymmetricSubalgebra e).toAlgHom.comp ((SymmetricFunction.specialization R d).codRestrict _
    fun x => (mem_symmetricSubalgebra _).mpr (SymmetricFunction.isSymmetric_specialization d x))

omit [Fintype σ] [DecidableEq σ] in
private theorem coe_toSymmetricSubalgebra (x : SymmetricFunction R) :
    (toSymmetricSubalgebra e x : MvPolynomial σ R) =
      rename e (SymmetricFunction.specialization R d x) := by
  rw [toSymmetricSubalgebra, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    renameSymmetricSubalgebra_apply_coe, AlgHom.coe_codRestrict]

omit [DecidableEq σ] in
private theorem toSymmetricSubalgebra_of_stableEsymm (r : ℕ) :
    toSymmetricSubalgebra e (DirectSum.of _ r (stableEsymm R r)) = symmetricEsymm σ R r :=
  Subtype.ext (by simp [coe_toSymmetricSubalgebra, rename_esymm])

private theorem toSymmetricSubalgebra_of_stableHsymm (r : ℕ) :
    toSymmetricSubalgebra e (DirectSum.of _ r (stableHsymm R r)) = symmetricHsymm σ R r :=
  Subtype.ext (by simp [coe_toSymmetricSubalgebra, rename_hsymm])

omit [DecidableEq σ] in
private theorem toSymmetricSubalgebra_of_stablePsum {k : ℕ} (hk : k ≠ 0) :
    toSymmetricSubalgebra e (DirectSum.of _ k (stablePsum R hk)) =
      ⟨psum σ R k, psum_isSymmetric σ R k⟩ :=
  Subtype.ext (by simp [coe_toSymmetricSubalgebra, rename_psum])

private theorem finiteOmega_toSymmetricSubalgebra {n : ℕ} (hn : n ≤ d)
    (f : stableSymmetricSubmodule R n) :
    finiteOmega σ R (toSymmetricSubalgebra e (DirectSum.of _ n f)) =
      toSymmetricSubalgebra e (SymmetricFunction.omega R (DirectSum.of _ n f)) := by
  have hd : d = Fintype.card σ := by simpa using Fintype.card_congr e
  have h := SymmetricFunction.apply_eq_pow_mul_apply_of_stableEsymm (c := 1)
    (φ := (finiteOmega σ R).toAlgHom.comp (toSymmetricSubalgebra e))
    (ψ := (toSymmetricSubalgebra e).comp (SymmetricFunction.omega R).toAlgHom)
    (fun r hr => by
      have hr' : r + 1 ≤ Fintype.card σ := by omega
      simp [toSymmetricSubalgebra_of_stableEsymm, toSymmetricSubalgebra_of_stableHsymm, hr']) f
  simpa using h

end Comparison

/-- **`ω` commutes with the specialization to `d` variables in degrees at most `d`**: for a
symmetric function `f` of degree `n ≤ d`, `ω_d(f(x₁, …, x_d)) = (ω f)(x₁, …, x_d)`. -/
theorem finiteOmega_specialization {d n : ℕ} (hn : n ≤ d) (f : stableSymmetricSubmodule R n) :
    finiteOmega (Fin d) R ⟨SymmetricFunction.specialization R d (DirectSum.of _ n f),
        SymmetricFunction.isSymmetric_specialization d _⟩ =
      ⟨SymmetricFunction.specialization R d (SymmetricFunction.omega R (DirectSum.of _ n f)),
        SymmetricFunction.isSymmetric_specialization d _⟩ := by
  have h (x : SymmetricFunction R) : toSymmetricSubalgebra (Equiv.refl (Fin d)) x =
      ⟨SymmetricFunction.specialization R d x, SymmetricFunction.isSymmetric_specialization d x⟩ :=
    Subtype.ext (by simp [coe_toSymmetricSubalgebra])
  rw [← h, ← h, finiteOmega_toSymmetricSubalgebra _ hn]

/-! ### Values on the generators -/

/-- **`ω_d(h_k) = e_k` for `k ≤ d`.** -/
@[simp]
theorem finiteOmega_symmetricHsymm {k : ℕ} (hk : k ≤ Fintype.card σ) :
    finiteOmega σ R (symmetricHsymm σ R k) = symmetricEsymm σ R k := by
  have h := finiteOmega_toSymmetricSubalgebra (Fintype.equivFin σ).symm hk (stableHsymm R k)
  rwa [SymmetricFunction.omega_of_stableHsymm, toSymmetricSubalgebra_of_stableHsymm,
    toSymmetricSubalgebra_of_stableEsymm] at h

/-- **`ω_d(p_k) = (-1)^(k + 1) p_k` for `1 ≤ k ≤ d`.** -/
@[simp]
theorem finiteOmega_psum {k : ℕ} (hk₀ : k ≠ 0) (hk : k ≤ Fintype.card σ) :
    finiteOmega σ R ⟨psum σ R k, psum_isSymmetric σ R k⟩ =
      (-1) ^ (k + 1) * ⟨psum σ R k, psum_isSymmetric σ R k⟩ := by
  have h := finiteOmega_toSymmetricSubalgebra (Fintype.equivFin σ).symm hk (stablePsum R hk₀)
  rwa [SymmetricFunction.omega_of_stablePsum, map_mul, map_pow, map_neg, map_one,
    toSymmetricSubalgebra_of_stablePsum] at h

/-- `ω_d` turns a polynomial in `e₁, …, e_n` into the same polynomial in `h₁, …, h_n`, for
`n ≤ d`. -/
@[simp]
theorem finiteOmega_esymmAlgHom {n : ℕ} (hn : n ≤ Fintype.card σ) (p : MvPolynomial (Fin n) R) :
    finiteOmega σ R (MvPolynomial.esymmAlgHom σ R n p) = hsymmAlgHom σ R n p := by
  have h : (finiteOmega σ R).toAlgHom.comp (MvPolynomial.esymmAlgHom σ R n) = hsymmAlgHom σ R n :=
    MvPolynomial.algHom_ext fun i => Subtype.ext <| by
      have hi : (i : ℕ) + 1 ≤ Fintype.card σ := by omega
      simp [hi]
  exact DFunLike.congr_fun h p

/-- **`ω_d` is an involution.** -/
@[simp]
theorem finiteOmega_finiteOmega (p : symmetricSubalgebra σ R) :
    finiteOmega σ R (finiteOmega σ R p) = p := by
  have h : (finiteOmega σ R).toAlgHom.comp (finiteOmega σ R).toAlgHom = AlgHom.id R _ :=
    symmetricSubalgebra_algHom_ext fun r hr => by simp [Nat.succ_le_of_lt hr]
  exact DFunLike.congr_fun h p

/-- `ω_d` is its own inverse. -/
@[simp]
theorem finiteOmega_symm : (finiteOmega σ R).symm = finiteOmega σ R :=
  AlgEquiv.ext fun x => (AlgEquiv.symm_apply_eq _).mpr (finiteOmega_finiteOmega x).symm

/-- `ω_d` turns a polynomial in `h₁, …, h_n` into the same polynomial in `e₁, …, e_n`, for
`n ≤ d`. -/
@[simp]
theorem finiteOmega_hsymmAlgHom {n : ℕ} (hn : n ≤ Fintype.card σ) (p : MvPolynomial (Fin n) R) :
    finiteOmega σ R (hsymmAlgHom σ R n p) = MvPolynomial.esymmAlgHom σ R n p := by
  rw [← finiteOmega_esymmAlgHom hn, finiteOmega_finiteOmega]

/-- **The bound `k ≤ d` in `ω_d(h_k) = e_k` is sharp**: for `k > d` the right side is `0`, while
`h_k ≠ 0` and `ω_d` is injective. -/
theorem finiteOmega_symmetricHsymm_eq_iff [Nonempty σ] [Nontrivial R] {k : ℕ} :
    finiteOmega σ R (symmetricHsymm σ R k) = symmetricEsymm σ R k ↔ k ≤ Fintype.card σ := by
  refine ⟨fun h => ?_, finiteOmega_symmetricHsymm⟩
  by_contra! hk
  rw [symmetricEsymm_eq_zero_of_lt hk, map_eq_zero_iff _ (finiteOmega σ R).injective] at h
  exact hsymm_ne_zero k (by simpa using congrArg Subtype.val h)

/-! ### Values on the products indexed by partitions -/

section Partition

variable {n : ℕ} {μ : n.Partition}

/-- **`ω_d(e_μ) = h_μ` when the parts of `μ` are at most `d`.** -/
@[simp]
theorem finiteOmega_esymmPart (hμ : ∀ i ∈ μ.parts, i ≤ Fintype.card σ) :
    finiteOmega σ R ⟨esymmPart σ R μ, esymmPart_isSymmetric R μ⟩ =
      ⟨hsymmPart σ R μ, hsymmPart_isSymmetric R μ⟩ := by
  have he : (⟨esymmPart σ R μ, esymmPart_isSymmetric R μ⟩ : symmetricSubalgebra σ R) =
      (μ.parts.map (symmetricEsymm σ R)).prod := Subtype.ext (by simp [esymmPart])
  have hh : (⟨hsymmPart σ R μ, hsymmPart_isSymmetric R μ⟩ : symmetricSubalgebra σ R) =
      (μ.parts.map (symmetricHsymm σ R)).prod := Subtype.ext (by simp [hsymmPart])
  rw [he, hh, map_multiset_prod, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun i hi => finiteOmega_symmetricEsymm (hμ i hi))

/-- **`ω_d(h_μ) = e_μ` when the parts of `μ` are at most `d`.** -/
@[simp]
theorem finiteOmega_hsymmPart (hμ : ∀ i ∈ μ.parts, i ≤ Fintype.card σ) :
    finiteOmega σ R ⟨hsymmPart σ R μ, hsymmPart_isSymmetric R μ⟩ =
      ⟨esymmPart σ R μ, esymmPart_isSymmetric R μ⟩ := by
  rw [← finiteOmega_esymmPart hμ, finiteOmega_finiteOmega]

/-- **`ω_d(p_μ) = (-1)^(n - ℓ(μ)) p_μ` when the parts of `μ` are at most `d`**, where `μ` is a
partition of `n` with `ℓ(μ)` parts. -/
@[simp]
theorem finiteOmega_psumPart (hμ : ∀ i ∈ μ.parts, i ≤ Fintype.card σ) :
    finiteOmega σ R ⟨psumPart σ R μ, psumPart_isSymmetric R μ⟩ =
      (-1) ^ (n - μ.parts.card) * ⟨psumPart σ R μ, psumPart_isSymmetric R μ⟩ := by
  let e := (Fintype.equivFin σ).symm
  have hp : toSymmetricSubalgebra e (DirectSum.of _ n (stablePsumPart R μ)) =
      ⟨psumPart σ R μ, psumPart_isSymmetric R μ⟩ :=
    Subtype.ext (by simp [coe_toSymmetricSubalgebra, psumPart, map_multiset_prod, rename_psum])
  have h : finiteOmega σ R (toSymmetricSubalgebra e (DirectSum.of _ n (stablePsumPart R μ))) =
      toSymmetricSubalgebra e
        (SymmetricFunction.omega R (DirectSum.of _ n (stablePsumPart R μ))) := by
    simp only [SymmetricFunction.of_stablePsumPart, map_multiset_prod, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun x hx => ?_)
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_pmap.mp hx
    exact finiteOmega_toSymmetricSubalgebra e (hμ i hi) _
  rwa [SymmetricFunction.omega_of_stablePsumPart, map_mul, map_pow, map_neg, map_one, hp] at h

end Partition

/-! ### Renaming the variables and changing the coefficients -/

/-- **`ω_d` commutes with renaming the variables** along a bijection `e : σ ≃ τ`. -/
@[simp]
theorem finiteOmega_renameSymmetricSubalgebra {τ : Type*} [Fintype τ] [DecidableEq τ] (e : σ ≃ τ)
    (p : symmetricSubalgebra σ R) :
    finiteOmega τ R (renameSymmetricSubalgebra e p) =
      renameSymmetricSubalgebra e (finiteOmega σ R p) := by
  have he (k : ℕ) : renameSymmetricSubalgebra e (symmetricEsymm σ R k) = symmetricEsymm τ R k :=
    Subtype.ext (by simp [rename_esymm])
  have hh (k : ℕ) : renameSymmetricSubalgebra e (symmetricHsymm σ R k) = symmetricHsymm τ R k :=
    Subtype.ext (by simp [rename_hsymm])
  have h : (finiteOmega τ R).toAlgHom.comp (renameSymmetricSubalgebra e).toAlgHom =
      (renameSymmetricSubalgebra e).toAlgHom.comp (finiteOmega σ R).toAlgHom :=
    symmetricSubalgebra_algHom_ext fun r hr => by
      have hσ : r + 1 ≤ Fintype.card σ := hr
      have hτ : r + 1 ≤ Fintype.card τ := hσ.trans_eq (Fintype.card_congr e)
      simp [he, hh, hσ, hτ]
  exact DFunLike.congr_fun h p

/-- **`ω_d` commutes with changing the coefficients** along a ring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_finiteOmega {S : Type*} [CommRing S] (f : R →+* S) (p : symmetricSubalgebra σ R) :
    map f (finiteOmega σ R p : MvPolynomial σ R) =
      finiteOmega σ S ⟨map f p, p.property.map f⟩ := by
  rw [finiteOmega_apply, finiteOmega_apply, ← map_esymmAlgEquiv_symm, hsymmAlgHom_apply,
    hsymmAlgHom_apply, map_aeval_eq_aeval_map_map]
  simp only [map_hsymm]

end TauCeti
