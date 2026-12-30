/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Scale
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Expand
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis

/-!
# The Adams operations in the monomial basis

For `n ≠ 0`, the Adams operation `ψ_n` of `TauCeti.SymmetricFunction.adams` substitutes `xᵢⁿ` for
`xᵢ`. On the monomial symmetric functions it multiplies the parts of the partition by `n`:

`ψ_n(m_μ) = m_(nμ)`,

with `nμ` the partition `Nat.Partition.scale n μ`. So the coordinate of `ψ_n(f)` in the monomial
basis at `nμ` is the coordinate of `f` at `μ`, and its coordinates at the partitions with a part not
divisible by `n` are zero.

As `h_k` is the sum of all `m_μ` with `μ ⊢ k` and `e_k = m_(1ᵏ)`, this gives the monomial expansions
of `ψ_n(h_k)`, the sum of the `m_ν` over the partitions `ν` of `n k` with all parts divisible by
`n`, and of `ψ_n(e_k) = m_(nᵏ)`. Over a binomial ring, `ψ_n(f)` is the plethysm `p_n[f]`
(`TauCeti.SymmetricFunction.plethysm_symmetricFunction_binomial_of_stablePsum`).

## Main results

* `TauCeti.SymmetricFunction.adams_of_stableMsymm`: `ψ_n(m_μ) = m_(nμ)`.
* `TauCeti.SymmetricFunction.adams_of_stableHsymm_eq_sum_of_stableMsymm`: `ψ_n(h_k)` is the sum of
  the `m_(nμ)` over the partitions `μ` of `k`.
* `TauCeti.SymmetricFunction.adams_of_stableEsymm`: `ψ_n(e_k) = m_(nᵏ)`.
* `TauCeti.SymmetricFunction.monomialBasis_repr_adams`: the monomial coordinates of `ψ_n(f)` are
  those of `f`, carried along `μ ↦ nμ`; pointwise,
  `TauCeti.SymmetricFunction.monomialBasis_repr_adams_scale` and
  `TauCeti.SymmetricFunction.monomialBasis_repr_adams_eq_zero`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8: the plethysm `p_n ∘ f`, which is `f(x₀ⁿ, x₁ⁿ, …)`.
-/

public section

namespace TauCeti

open DirectSum

variable (n : ℕ) [NeZero n] {k : ℕ}

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **`ψ_n(m_μ) = m_(nμ)`**, degree by degree: the Adams operation multiplies the parts of the
partition of a monomial symmetric function by `n`. -/
@[simp]
theorem stableSymmetricAdams_stableMsymm (μ : k.Partition) :
    stableSymmetricAdams R n k (stableMsymm R μ) = stableMsymm R (μ.scale n) :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

namespace SymmetricFunction

/-- **`ψ_n(m_μ) = m_(nμ)`**: the Adams operation multiplies the parts of the partition of a monomial
symmetric function by `n`. -/
theorem adams_of_stableMsymm (μ : k.Partition) :
    adams R n (of _ k (stableMsymm R μ)) = of _ (n * k) (stableMsymm R (μ.scale n)) := by
  rw [adams_of, stableSymmetricAdams_stableMsymm]

/-- **`ψ_n(e_k) = m_(nᵏ)`**: the Adams operation sends the elementary symmetric function to the
monomial symmetric function of the partition with `k` parts equal to `n`. -/
theorem adams_of_stableEsymm (k : ℕ) :
    adams R n (of _ k (stableEsymm R k)) =
      of _ (n * k) (stableMsymm R ((Nat.Partition.ones k).scale n)) := by
  rw [← stableMsymm_ones, adams_of_stableMsymm]

/-- **The monomial expansion of `ψ_n(h_k)`**: it is the sum of the monomial symmetric functions
`m_(nμ)` over the partitions `μ` of `k`. -/
theorem adams_of_stableHsymm_eq_sum_of_stableMsymm (k : ℕ) :
    adams R n (of _ k (stableHsymm R k)) =
      ∑ μ : k.Partition, of _ (n * k) (stableMsymm R (μ.scale n)) := by
  simp only [stableHsymm_eq_sum_stableMsymm, map_sum, adams_of_stableMsymm]

end SymmetricFunction

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **The monomial coordinates of `ψ_n(f)`**, degree by degree: they are those of `f`, the
coordinate at `μ` being moved to `nμ`. -/
theorem stableMsymmBasis_repr_stableSymmetricAdams (f : stableSymmetricSubmodule R k) :
    (stableMsymmBasis R (n * k)).repr (stableSymmetricAdams R n k f) =
      ((stableMsymmBasis R k).repr f).mapDomain (Nat.Partition.scale n) := by
  have h : (stableMsymmBasis R (n * k)).repr.toLinearMap ∘ₗ stableSymmetricAdams R n k =
      Finsupp.lmapDomain R R (Nat.Partition.scale n) ∘ₗ
        (stableMsymmBasis R k).repr.toLinearMap :=
    (stableMsymmBasis R k).ext fun μ => by simp
  exact LinearMap.congr_fun h f

/-- The monomial coordinate of `ψ_n(f)` at `nμ` is the coordinate of `f` at `μ`. -/
@[simp]
theorem stableMsymmBasis_repr_stableSymmetricAdams_scale (f : stableSymmetricSubmodule R k)
    (μ : k.Partition) :
    (stableMsymmBasis R (n * k)).repr (stableSymmetricAdams R n k f) (μ.scale n) =
      (stableMsymmBasis R k).repr f μ := by
  rw [stableMsymmBasis_repr_stableSymmetricAdams,
    Finsupp.mapDomain_apply_of_injective (Nat.Partition.scale_injective (NeZero.ne n))]

/-- The monomial coordinate of `ψ_n(f)` at a partition with a part not divisible by `n` is zero. -/
theorem stableMsymmBasis_repr_stableSymmetricAdams_eq_zero (f : stableSymmetricSubmodule R k)
    {ν : (n * k).Partition} (hν : ¬∀ r ∈ ν.parts, n ∣ r) :
    (stableMsymmBasis R (n * k)).repr (stableSymmetricAdams R n k f) ν = 0 := by
  rw [stableMsymmBasis_repr_stableSymmetricAdams]
  exact Finsupp.mapDomain_of_notMem_range _ _ fun h => hν (Nat.Partition.exists_scale_eq_iff.1 h)

namespace SymmetricFunction

/-- **The monomial coordinates of `ψ_n(f)`** are those of `f`, the coordinate at `μ` being moved to
`nμ`. -/
theorem monomialBasis_repr_adams (f : SymmetricFunction R) :
    (monomialBasis R).repr (adams R n f) =
      ((monomialBasis R).repr f).mapDomain fun μ => ⟨n * μ.1, μ.2.scale n⟩ := by
  have h : (monomialBasis R).repr.toLinearMap ∘ₗ (adams R n).toLinearMap =
      Finsupp.lmapDomain R R (fun μ : Σ k : ℕ, k.Partition => ⟨n * μ.1, μ.2.scale n⟩) ∘ₗ
        (monomialBasis R).repr.toLinearMap :=
    (monomialBasis R).ext fun μ => by
      have hμ : adams R n (monomialBasis R μ) = monomialBasis R ⟨n * μ.1, μ.2.scale n⟩ := by
        rw [monomialBasis_apply, monomialBasis_apply, adams_of_stableMsymm]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap, hμ,
        Module.Basis.repr_self, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact LinearMap.congr_fun h f

/-- The monomial coordinate of `ψ_n(f)` at `nμ` is the coordinate of `f` at `μ`. -/
theorem monomialBasis_repr_adams_scale (f : SymmetricFunction R) (μ : k.Partition) :
    (monomialBasis R).repr (adams R n f) ⟨n * k, μ.scale n⟩ = (monomialBasis R).repr f ⟨k, μ⟩ := by
  have hinj : Function.Injective
      fun μ : Σ k : ℕ, k.Partition => (⟨n * μ.1, μ.2.scale n⟩ : Σ k : ℕ, k.Partition) := by
    rintro ⟨j, μ⟩ ⟨l, ν⟩ h
    obtain rfl : j = l := Nat.eq_of_mul_eq_mul_left (NeZero.pos n) (congrArg Sigma.fst h)
    have hμ : μ.scale n = ν.scale n := sigma_mk_injective h
    rw [Nat.Partition.scale_injective (NeZero.ne n) hμ]
  rw [monomialBasis_repr_adams]
  exact Finsupp.mapDomain_apply_of_injective hinj _ ⟨k, μ⟩

/-- The monomial coordinate of `ψ_n(f)` at a partition with a part not divisible by `n` is zero. In
particular it is zero at the partitions of the numbers not divisible by `n`. -/
theorem monomialBasis_repr_adams_eq_zero (f : SymmetricFunction R) {m : ℕ} {ν : m.Partition}
    (hν : ¬∀ r ∈ ν.parts, n ∣ r) : (monomialBasis R).repr (adams R n f) ⟨m, ν⟩ = 0 := by
  rw [monomialBasis_repr_adams]
  refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨μ, hμ⟩ => hν ?_
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hμ
  exact Nat.Partition.exists_scale_eq_iff.1 ⟨μ.2, eq_of_heq h⟩

end SymmetricFunction

end CommRing

end TauCeti
