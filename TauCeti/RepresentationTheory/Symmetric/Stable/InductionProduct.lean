/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.InductionProduct
public import TauCeti.RepresentationTheory.Symmetric.Stable.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.PowerSum

/-!
# Induction and the stable Frobenius characteristic

The stable Frobenius characteristic takes induction from the consecutive block subgroup
`Sₙ × Sₘ ≤ S_(n+m)` to multiplication of symmetric functions. The degreewise statement uses
`stableSymmetricMul`; its image in the direct sum ring `SymmetricFunction ℂ` is ordinary
multiplication. Thus induction products can be computed using identities of symmetric functions,
without choosing an alphabet large enough for each intermediate degree.

For an arbitrary subgroup `S` of `Sₙ`, the characteristic of a class function induced from `S` is
the average over `S` of the power-sum products of the cycle types, weighted by the inducing class
function. When `S` is the image of an injective homomorphism `φ : G → Sₙ`, the average can be taken
over `G`; this is the form to use for a group embedded in `Sₙ`, such as a wreath product
`Sₖ ≀ Sₘ` with `k ≥ 1`, acting on `m` blocks of `k` points.

The proofs project to finitely many variables and use the finite-variable theorems
`TauCeti.frobeniusCharacteristic_indClassFunction` and
`TauCeti.frobeniusCharacteristic_inductionProduct`.

## Main results

* `TauCeti.stableFrobeniusCharacteristic_indClassFunction`:
  `ch_n(Ind_S F) = (1 / |S|) ∑_{s ∈ S} F(s) p_{ρ(s)}`.
* `TauCeti.stableFrobeniusCharacteristic_indClassFunction_range`: for `φ : G → Sₙ` injective,
  the characteristic of `f` induced along `φ` is `(1 / |G|) ∑_{g ∈ G} f(g) p_{ρ(φ g)}`.
* `TauCeti.stableFrobeniusCharacteristic_inductionProduct`: `ch(f ∘ g) = ch(f) · ch(g)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7, (7.3)–(7.4).
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Chapter 7, Appendix 2,
  pp. 448–449, for the characteristic of an induced class function as an average over the subgroup.
* [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) at
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/SymmetricGroupCharacter/InducedCharacteristic.lean`, whose
  `EnumerativeCombinatorics.charMap_indClassFun_eq_sum` states the formula for a function induced
  along a homomorphism to `Sₙ`.
-/

public section

namespace TauCeti

open Equiv

/-- **The Frobenius characteristic of an induced class function** is the average over the subgroup
of the power-sum products of the cycle types, weighted by the inducing class function: for a
subgroup `S` of `Sₙ` and a class function `F` of `S`,
`ch_n(Ind_S F) = (1 / |S|) ∑_{s ∈ S} F(s) p_{ρ(s)}`, where the partition `ρ(s)` of `n` is the
cycle type of `s`, fixed points included. -/
theorem stableFrobeniusCharacteristic_indClassFunction {n : ℕ} {S : Subgroup (Perm (Fin n))}
    [Fintype S] (F : ClassFunction ℂ S) :
    stableFrobeniusCharacteristic n (Subgroup.indClassFunction S F) =
      (Nat.card S : ℂ)⁻¹ • ∑ s : S, F.val s •
        stablePsumPart ℂ
          ((partitionEquivConjClasses n).symm (ConjClasses.mk (s : Perm (Fin n)))) := by
  apply stableSymmetricProj_injective (d := n) le_rfl
  apply Subtype.ext
  rw [stableSymmetricProj_stableFrobeniusCharacteristic le_rfl,
    frobeniusCharacteristic_indClassFunction]
  simp only [map_smul, map_sum, Submodule.coe_smul, Submodule.coe_sum,
    coe_stableSymmetricProj_stablePsumPart,
    psumPart_partitionEquivConjClasses_symm_mk]
  -- The finite-variable theorem enumerates `S` classically.
  congr!

/-- **The Frobenius characteristic of a class function induced along an injective homomorphism**
`φ : G → Sₙ`: transporting a class function `f` of `G` to the image of `φ` and inducing it to `Sₙ`
gives a class function with characteristic `(1 / |G|) ∑_{g ∈ G} f(g) p_{ρ(φ g)}`, where the
partition `ρ(φ g)` of `n` is the cycle type of `φ g`, fixed points included. -/
theorem stableFrobeniusCharacteristic_indClassFunction_range {G : Type*} [Group G] [Fintype G]
    {n : ℕ} {φ : G →* Perm (Fin n)} (hφ : Function.Injective φ) (f : ClassFunction ℂ G) :
    stableFrobeniusCharacteristic n (Subgroup.indClassFunction φ.range
        (ClassFunction.comap (MonoidHom.ofInjective hφ).symm.toMonoidHom f)) =
      (Nat.card G : ℂ)⁻¹ • ∑ g : G, f.val g •
        stablePsumPart ℂ ((partitionEquivConjClasses n).symm (ConjClasses.mk (φ g))) := by
  have := Fintype.ofFinite φ.range
  rw [stableFrobeniusCharacteristic_indClassFunction,
    ← Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv]
  congr 1
  refine (Fintype.sum_equiv (MonoidHom.ofInjective hφ).toEquiv _ _ fun g => ?_).symm
  simp [-partitionEquivConjClasses_symm_mk, MonoidHom.ofInjective_apply]

/-- The stable Frobenius characteristic takes the induction product of class functions to the
product of their homogeneous symmetric functions. -/
@[simp]
theorem stableFrobeniusCharacteristic_inductionProduct {n m : ℕ}
    (f : ClassFunction ℂ (Perm (Fin n))) (g : ClassFunction ℂ (Perm (Fin m))) :
    stableFrobeniusCharacteristic (n + m) (ClassFunction.inductionProduct f g) =
      stableSymmetricMul ℂ n m (stableFrobeniusCharacteristic n f)
        (stableFrobeniusCharacteristic m g) := by
  apply stableSymmetricProj_injective (d := n + m) le_rfl
  apply Subtype.ext
  rw [stableSymmetricProj_stableFrobeniusCharacteristic le_rfl,
    coe_stableSymmetricProj_stableSymmetricMul,
    stableSymmetricProj_stableFrobeniusCharacteristic (Nat.le_add_right n m),
    stableSymmetricProj_stableFrobeniusCharacteristic (Nat.le_add_left m n)]
  exact frobeniusCharacteristic_inductionProduct (by simp) f g

/-- In the ring of symmetric functions, the characteristic of an induction product is the
ordinary product of the two characteristics. -/
theorem of_stableFrobeniusCharacteristic_inductionProduct {n m : ℕ}
    (f : ClassFunction ℂ (Perm (Fin n))) (g : ClassFunction ℂ (Perm (Fin m))) :
    (DirectSum.of _ (n + m)
      (stableFrobeniusCharacteristic (n + m) (ClassFunction.inductionProduct f g)) :
        SymmetricFunction ℂ) =
      DirectSum.of _ n (stableFrobeniusCharacteristic n f) *
        DirectSum.of _ m (stableFrobeniusCharacteristic m g) := by
  rw [DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
    stableFrobeniusCharacteristic_inductionProduct]

end TauCeti
