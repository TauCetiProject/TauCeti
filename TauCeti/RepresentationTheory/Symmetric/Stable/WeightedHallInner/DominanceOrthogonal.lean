/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.LinearAlgebra.BilinearMap.Gram.Nondegenerate.Basic

/-!
# Orthogonalizing the monomial symmetric functions along the dominance order

Let `R` be a commutative `ℚ`-algebra and `c : ℕ → R` a weight on the part sizes, with its deformed
Hall inner product `⟨p_μ, p_ν⟩_c = δ_(μν) z_μ ∏ᵢ c(μᵢ)`
(`TauCeti.SymmetricFunction.weightedHallInner`). For a partition `λ` we study the symmetric
functions

`f = m_λ + ∑_{μ ◁ λ} a_μ m_μ` with `⟨f, m_μ⟩_c = 0` for every `μ ◁ λ`,

where `μ ◁ λ` means that `λ` strictly dominates `μ`. We call them dominance-orthogonal at `λ`. For
the weight `(1 - qʳ) / (1 - tʳ)` and generic `q` and `t` this is the Macdonald function
`P_λ(q, t)`, and the weights `1 / (1 - tʳ)` belong to its value at `q = 0`.

The coefficients `a_μ` solve a linear system whose matrix is the Gram matrix of the `m_μ`, `μ ◁ λ`.
So `f` exists and is unique as soon as the determinant of this matrix,
`TauCeti.SymmetricFunction.dominanceGramDet c λ`, is a unit of `R`, and then `f` is compatible with
every change of coefficients. The determinant is nonzero when the form is anisotropic, for instance
when it is positive definite, and also for the weights `1 / (1 - tʳ)` with `t` transcendental
over `ℚ`, in an arbitrary field of characteristic zero.

## Main definitions

* `TauCeti.SymmetricFunction.dominanceGramDet c λ`: the Gram determinant of the monomial symmetric
  functions `m_μ` with `μ` strictly dominated by `λ`.
* `TauCeti.SymmetricFunction.IsDominanceOrthogonal c λ f`: `f` is monic in `m_λ`, its other terms
  are strictly dominance-lower, and it is orthogonal to every `m_μ` with `μ ◁ λ`.

## Main results

* `TauCeti.SymmetricFunction.map_dominanceGramDet`: the Gram determinants are compatible with a
  change of coefficients.
* `TauCeti.SymmetricFunction.dominanceGramDet_ne_zero_of_anisotropic`,
  `TauCeti.SymmetricFunction.dominanceGramDet_inv_one_sub_pow_ne_zero`: they are nonzero for an
  anisotropic form, and for the weights `1 / (1 - tʳ)` with `t` transcendental.
* `TauCeti.SymmetricFunction.existsUnique_isDominanceOrthogonal`: existence and uniqueness when the
  Gram determinant is a unit.
* `TauCeti.SymmetricFunction.IsDominanceOrthogonal.map`: compatibility with a change of
  coefficients.
* `TauCeti.SymmetricFunction.IsDominanceOrthogonal.weightedHallInner_eq_zero`: such an `f` is
  orthogonal to every symmetric function all of whose terms are strictly dominated by `λ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 4, (4.7), p. 322: the characterization of `P_λ(q, t)` by triangularity and orthogonality;
  Chapter III, Section 4: the scalar product with the weights `1 / (1 - tʳ)`.
-/

public section

open DirectSum Polynomial

namespace TauCeti.SymmetricFunction

variable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Gram determinants -/

/-- **The Gram determinant of the monomial symmetric functions below `λ`**: the determinant of the
matrix `⟨m_μ, m_ν⟩_c`, where `μ` and `ν` run over the partitions strictly dominated by `λ`. It is
`1` when there are none. -/
noncomputable def dominanceGramDet (c : ℕ → R) (lam : n.Partition) : R :=
  (weightedHallInner R c).gramDet
    fun μ : {μ : n.Partition // lam.StrictlyDominates μ} ↦ of _ n (stableMsymm R μ.val)

/-- The defining formula: `dominanceGramDet c λ` is the Gram determinant for the weighted form of
the family of the `m_μ` with `μ` strictly dominated by `λ`. -/
theorem dominanceGramDet_def (c : ℕ → R) (lam : n.Partition) :
    dominanceGramDet c lam = (weightedHallInner R c).gramDet
      fun μ : {μ : n.Partition // lam.StrictlyDominates μ} ↦ of _ n (stableMsymm R μ.val) :=
  (rfl)

/-- **Changing the coefficients commutes with the Gram determinants.** -/
@[simp]
theorem map_dominanceGramDet {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (c : ℕ → R)
    (lam : n.Partition) :
    f (dominanceGramDet c lam) = dominanceGramDet (fun r ↦ f (c r)) lam :=
  LinearMap.BilinForm.map_gramDet f fun μ ν ↦ by simp [← weightedHallInner_map]

/-- The Gram determinants depend only on the weights of positive part sizes. -/
theorem dominanceGramDet_congr {c c' : ℕ → R} (h : ∀ r, 0 < r → c r = c' r) (lam : n.Partition) :
    dominanceGramDet c lam = dominanceGramDet c' lam := by
  rw [dominanceGramDet_def, weightedHallInner_congr h, dominanceGramDet_def]

/-- **The Gram determinants are nonzero for an anisotropic form**, over an integral domain. This
applies to positive definite forms, for instance to positive weights over an ordered ring
(`TauCeti.SymmetricFunction.posDef_toQuadraticMap_weightedHallInner`). -/
theorem dominanceGramDet_ne_zero_of_anisotropic [IsDomain R] {c : ℕ → R}
    (hc : (weightedHallInner R c).toQuadraticMap.Anisotropic) (lam : n.Partition) :
    dominanceGramDet c lam ≠ 0 := by
  have h := (monomialBasis R).linearIndependent.comp
    (fun μ : {μ : n.Partition // lam.StrictlyDominates μ} ↦ ⟨n, μ.val⟩)
    (sigma_mk_injective.comp Subtype.val_injective)
  rw [dominanceGramDet_def]
  simpa only [Function.comp_def, monomialBasis_apply] using
    LinearMap.BilinForm.gramDet_ne_zero_of_anisotropic hc h

/-- **The Gram determinants are nonzero for the weights `1 / (1 - tʳ)`** when `t` is an element of a
field of characteristic zero that is transcendental over `ℚ`. -/
theorem dominanceGramDet_inv_one_sub_pow_ne_zero {k : Type*} [Field k] [CharZero k] {t : k}
    (ht : Transcendental ℚ t) (lam : n.Partition) :
    dominanceGramDet (fun r ↦ (1 - t ^ r)⁻¹) lam ≠ 0 := by
  -- The determinant is the value at `t` of a rational function that is regular at `0`. Its value at
  -- `0` is the determinant for the Hall inner product, which is positive definite over `ℚ`.
  have : (Ideal.span {(X : ℚ[X])}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  let P := (Ideal.span {(X : ℚ[X])}).primeCompl
  have hP (p : P) : p.val.coeff 0 ≠ 0 :=
    fun h ↦ p.property (Ideal.mem_span_singleton.2 (X_dvd_iff.2 h))
  have hinj : Function.Injective (aeval (R := ℚ) t) := transcendental_iff_injective.1 ht
  let ι : Localization P →+* k := IsLocalization.lift (M := P) (g := (aeval (R := ℚ) t).toRingHom)
    fun p ↦ IsUnit.mk0 _ ((map_ne_zero_iff _ hinj).2 fun h ↦ hP p (by simp [h]))
  let ε : Localization P →+* ℚ := IsLocalization.lift (M := P) (g := evalRingHom 0)
    fun p ↦ IsUnit.mk0 _ (by simpa [← coeff_zero_eq_eval_zero] using hP p)
  let s : Localization P := algebraMap ℚ[X] _ X
  have hs (r : ℕ) (hr : 0 < r) : ∃ c, (1 - s ^ r) * c = 1 := by
    have h : (1 - X ^ r : ℚ[X]) ∈ P := fun h ↦ by
      simpa [hr.ne] using X_dvd_iff.1 (Ideal.mem_span_singleton.1 h)
    simpa [s] using (IsLocalization.map_units (Localization P) ⟨_, h⟩).exists_right_inv
  choose! c hc using hs
  have hcι (r : ℕ) (hr : 0 < r) : ι (c r) = (1 - t ^ r)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by simpa [ι, s] using congrArg ι (hc r hr))
  have hcε (r : ℕ) (hr : 0 < r) : ε (c r) = 1 := by simpa [ε, s, hr.ne'] using congrArg ε (hc r hr)
  have hι : Function.Injective ι := by
    refine (IsLocalization.lift_injective_iff _).2 fun x y ↦ ?_
    rw [(IsLocalization.injective (Localization P)
      (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(X : ℚ[X])}))).eq_iff]
    exact hinj.eq_iff.symm
  rw [← dominanceGramDet_congr hcι, ← map_dominanceGramDet, map_ne_zero_iff ι hι]
  refine fun h ↦ dominanceGramDet_ne_zero_of_anisotropic (c := fun r ↦ ε (c r))
    (posDef_toQuadraticMap_weightedHallInner fun r hr ↦ by simp [hcε r hr]).anisotropic lam ?_
  rw [← map_dominanceGramDet, h, map_zero]

/-! ### Dominance-orthogonal symmetric functions -/

/-- **Dominance-orthogonal symmetric functions**: `f` has the form `m_λ + ∑_{μ ◁ λ} a_μ m_μ`, where
`μ ◁ λ` means that `λ` strictly dominates `μ`, and is orthogonal to `m_μ` for every `μ ◁ λ`, for the
Hall inner product with power-sum weights `c`. -/
structure IsDominanceOrthogonal (c : ℕ → R) (lam : n.Partition)
    (f : stableSymmetricSubmodule R n) : Prop where
  /-- `f` is monic in `m_λ`. -/
  repr_self : (stableMsymmBasis R n).repr f lam = 1
  /-- Only monomial symmetric functions `m_μ` with `μ` dominated by `λ` occur in `f`. -/
  dominates : ∀ μ, (stableMsymmBasis R n).repr f μ ≠ 0 → lam.Dominates μ
  /-- `f` is orthogonal to `m_μ` for every `μ` strictly dominated by `λ`. -/
  orthogonal : ∀ μ, lam.StrictlyDominates μ →
    weightedHallInner R c (of _ n f) (of _ n (stableMsymm R μ)) = 0

/-- **Existence and uniqueness of the dominance-orthogonal symmetric function at `λ`**, when the
Gram determinant of the `m_μ` with `μ` strictly dominated by `λ` is a unit. -/
theorem existsUnique_isDominanceOrthogonal {c : ℕ → R} {lam : n.Partition}
    (h : IsUnit (dominanceGramDet c lam)) : ∃! f, IsDominanceOrthogonal c lam f := by
  -- The lower coordinates `a` of `f` solve the linear system given by the Gram matrix.
  have hsys (a : {μ : n.Partition // lam.StrictlyDominates μ} → R) (ν : n.Partition) :
      weightedHallInner R c (of _ n (stableMsymm R lam + ∑ μ, a μ • stableMsymm R μ.val))
          (of _ n (stableMsymm R ν)) = 0 ↔
        weightedHallInner R c (∑ μ, a μ • of _ n (stableMsymm R μ.val)) (of _ n (stableMsymm R ν)) =
          -weightedHallInner R c (of _ n (stableMsymm R lam)) (of _ n (stableMsymm R ν)) := by
    simp only [map_add, map_sum, of_smul, LinearMap.add_apply]
    rw [add_comm, add_eq_zero_iff_eq_neg]
  obtain ⟨a, ha, huniq⟩ := LinearMap.BilinForm.existsUnique_forall_apply_sum_smul_eq h
    fun ν ↦ -weightedHallInner R c (of _ n (stableMsymm R lam)) (of _ n (stableMsymm R ν.val))
  refine ⟨stableMsymm R lam + ∑ μ, a μ • stableMsymm R μ.val, ⟨?_, fun ν ↦ not_imp_comm.1 ?_,
    fun ν hν ↦ (hsys a ν).2 (ha ⟨ν, hν⟩)⟩, fun g hg ↦ ?_⟩
  · have (μ : {μ : n.Partition // lam.StrictlyDominates μ}) : μ.val ≠ lam :=
      (Nat.Partition.strictlyDominates_iff.1 μ.property).2.symm
    simp [this]
  · intro hν
    have (μ : {μ : n.Partition // lam.StrictlyDominates μ}) : μ.val ≠ ν := fun h ↦
      hν (h ▸ (Nat.Partition.strictlyDominates_iff.1 μ.property).1)
    have h' : lam ≠ ν := fun h ↦ hν (h ▸ lam.dominates_refl)
    simp [this, h']
  · have hexp := eq_stableMsymm_add_sum hg.repr_self hg.dominates
    have hga := huniq (fun μ ↦ (stableMsymmBasis R n).repr g μ) fun ν ↦
      (hsys _ ν).1 (hexp ▸ hg.orthogonal ν ν.property)
    exact hexp.trans (congrArg (fun a ↦ stableMsymm R lam + ∑ μ, a μ • stableMsymm R μ.val) hga)

namespace IsDominanceOrthogonal

variable {c : ℕ → R} {lam : n.Partition} {f : stableSymmetricSubmodule R n}

/-- **Changing the coefficients** along `φ` sends a dominance-orthogonal symmetric function for the
weights `c` to one for the weights `φ (c r)`. -/
theorem map (hf : IsDominanceOrthogonal c lam f) {S : Type*} [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) :
    IsDominanceOrthogonal (fun r ↦ φ (c r)) lam (stableSymmetricMap φ n f) where
  repr_self := by simp [hf.repr_self]
  dominates μ hμ := hf.dominates μ fun h ↦ hμ (by simp [h])
  orthogonal μ hμ := by
    rw [← stableSymmetricMap_stableMsymm φ, ← map_of, ← map_of, weightedHallInner_map,
      hf.orthogonal μ hμ, map_zero]

/-- Dominance-orthogonality depends only on the weights of positive part sizes. -/
theorem congr (hf : IsDominanceOrthogonal c lam f) {c' : ℕ → R} (h : ∀ r, 0 < r → c r = c' r) :
    IsDominanceOrthogonal c' lam f :=
  ⟨hf.repr_self, hf.dominates, weightedHallInner_congr h ▸ hf.orthogonal⟩

/-- **Orthogonality to all lower terms**: a symmetric function that is dominance-orthogonal at `λ`
is orthogonal to every `g` in which only `m_ν` with `ν` strictly dominated by `λ` occur, for
instance to those that are dominance-orthogonal at some `μ` strictly dominated by `λ`. -/
theorem weightedHallInner_eq_zero (hf : IsDominanceOrthogonal c lam f)
    {g : stableSymmetricSubmodule R n}
    (hg : ∀ ν, (stableMsymmBasis R n).repr g ν ≠ 0 → lam.StrictlyDominates ν) :
    weightedHallInner R c (of _ n f) (of _ n g) = 0 := by
  rw [← (stableMsymmBasis R n).sum_repr g, map_sum, map_sum]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [of_smul, map_smul, stableMsymmBasis_apply]
  by_cases h : (stableMsymmBasis R n).repr g ν = 0
  · rw [h, zero_smul]
  · rw [hf.orthogonal ν (hg ν h), smul_zero]

end IsDominanceOrthogonal

end TauCeti.SymmetricFunction
