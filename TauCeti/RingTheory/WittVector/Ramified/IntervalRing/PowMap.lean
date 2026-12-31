/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Hom.Ker
public import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.Rpow
public import TauCeti.RingTheory.LocalRing.ResidueField.FrobeniusFixed
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Boundary

import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Adjoining roots of the coefficients in the rings of relative period annuli

Let `B_[r,s]` be the interval ring of an `O`-algebra `A` with `π = 0` and a power-multiplicative
ring seminorm `f` (`TauCeti.RamifiedWittVector.IntervalRing`), and let `q` be the cardinality of the
residue field of `O`. If the `q`-th power map of `A` is surjective, then the finite sums of
Teichmüller monomials `πⁱ [a]` are dense in `B_[r,s]`. For a general `A` they are not.

The `qⁿ`-th power map of `A` is isometric from the seminorm `f` to the seminorm `f ^ (1 / qⁿ)`
(`RingSeminorm.natRoot`). So it induces an isometric map `Ψₙ` from `B_[r,s]` to the
interval ring of `A` for the seminorm `f ^ (1 / qⁿ)`. The source should be seen as a subring of the
target, which contains the `qⁿ`-th roots of the elements of `A`: for perfect `A`, the element
`V ^ n [a]` of `B_[r,s]` is `πⁿ [a ^ (1 / qⁿ)]`, and for every `A`, its image under `Ψₙ` is the
monomial `πⁿ [a]`. In this way every element of `B_[r,s]` is approximated by a finite sum of
monomials in the larger ring. This replaces a passage to the perfection of `A`, and norm estimates
for monomials apply to all `A`.

## Main definition

* `TauCeti.RamifiedWittVector.intervalRingPowMap`: the map `Ψₙ`.

## Main results

* `TauCeti.RamifiedWittVector.norm_intervalRingPowMap`: `Ψₙ` is isometric.
* `TauCeti.RamifiedWittVector.intervalRingPowMap_teichmullerMonomial`: `Ψₙ(πⁱ [a]) = πⁱ [a ^ (qⁿ)]`.
* `TauCeti.RamifiedWittVector.intervalRingPowMap_zpow_mul_boundedVerschiebung_pow`: the image of
  `πⁱ V ^ k [a]` is `πⁱ⁺ᵏ [a ^ (qⁿ⁻ᵏ)]` for `k ≤ n`.
* `TauCeti.RamifiedWittVector.teichmullerMonomial_mem_range_intervalRingPowMap`: all monomials
  `πⁱ [a]` are in the image of `Ψₙ`.
* `TauCeti.RamifiedWittVector.exists_norm_sub_sum_lt_and_intervalRingPowMap_eq_teichmullerMonomial`:
  the finite sums of elements that become monomials under some `Ψₖ` are dense in `B_[r,s]`.
* `TauCeti.RamifiedWittVector.exists_norm_intervalRingPowMap_sub_sum_teichmullerMonomial_lt`: every
  element of `B_[r,s]` becomes close to a finite sum of monomials under `Ψₙ` for some `n`.
-/

public section

/-- The `n`-th iterate of the Frobenius of an algebra over a local ring, whose residue field is
finite with `q` elements, is isometric from a power-multiplicative ring seminorm `f` to
`f ^ (1 / qⁿ)`. -/
theorem IsPowMul.ringSeminormNatRoot_frobeniusAlgHom_pow {O A F : Type*} [CommRing O]
    [IsLocalRing O] [Finite (IsLocalRing.ResidueField O)] [CommRing A] [Algebra O A] [FunLike F A ℝ]
    [RingSeminormClass F A ℝ] {f : F} (hpow : IsPowMul f)
    (h : IsLocalRing.maximalIdeal O ≤ RingHom.ker (algebraMap O A)) (n : ℕ) (a : A) :
    RingSeminorm.natRoot f (Nat.card (IsLocalRing.ResidueField O) ^ n)
      ((TauCeti.IsLocalRing.frobeniusAlgHom h ^ n) a) = f a := by
  rw [TauCeti.IsLocalRing.frobeniusAlgHom_pow_apply, hpow.ringSeminormNatRoot_pow]

namespace TauCeti.RamifiedWittVector

open _root_.IsLocalRing TauCeti.IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
  {π : O} [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  {A : Type*} [CommRing A] [Algebra O A] {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ]
  {f : F} {c r s : ℝ} (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
  (hr : 0 < r) (hs : 0 < s)

local notation "q" => Nat.card (ResidueField O)

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

local notation "B" => IntervalRing hpow hπ hc hr hs

/-- The Teichmüller representatives, in the bounded vectors. -/
local notation "τ" => boundedTeichmuller (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The Verschiebung of the bounded vectors. -/
local notation "V" => boundedVerschiebung (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The uniformizer `π` as a unit of the interval ring. -/
local notation "u" => intervalRingUniformizer hpow hπ hc hr hs

/-- The interval ring for the seminorm `f ^ (1 / qⁿ)`. -/
local notation "B⟮" n "⟯" => IntervalRing (hpow.ringSeminormNatRoot (q ^ n)) hπ hc hr hs

/-- The Teichmüller monomials for the seminorm `f ^ (1 / qⁿ)`. -/
local notation "t⟮" n "⟯" =>
  teichmullerMonomial (hpow.ringSeminormNatRoot (q ^ n)) hπ hc hr hs

/-- The `qⁿ`-th power map of `A` as a map of `O`-algebras. -/
local notation "ψ⟮" n "⟯" => frobeniusAlgHom (O := O) (A := A)
  (Ideal.le_ker_of_le_span_singleton (le_of_eq Fact.out) hπ) ^ n

/-! ### The isometric map -/

/-- **The map `Ψₙ`** from the interval ring for the seminorm `f` to the one for `f ^ (1 / qⁿ)`,
induced by the `qⁿ`-th power map of the coefficient algebra `A`. -/
noncomputable def intervalRingPowMap (n : ℕ) : B →ₐ[O] B⟮n⟯ :=
  intervalRingMap hpow hπ hc hr hs (hpow.ringSeminormNatRoot (q ^ n)) hπ ψ⟮n⟯
    fun a ↦ (hpow.ringSeminormNatRoot_frobeniusAlgHom_pow _ n a).le

/-- By definition, `Ψₙ` is the functoriality map `intervalRingMap` of the `qⁿ`-th power map. -/
theorem intervalRingPowMap_def (n : ℕ) :
    intervalRingPowMap hpow hπ hc hr hs n =
      intervalRingMap hpow hπ hc hr hs (hpow.ringSeminormNatRoot (q ^ n)) hπ ψ⟮n⟯
        fun a ↦ (hpow.ringSeminormNatRoot_frobeniusAlgHom_pow _ n a).le :=
  (rfl)

/-- On bounded vectors, `Ψₙ` raises the coordinates to the `qⁿ`-th power. -/
@[simp]
theorem intervalRingPowMap_algebraMap (n : ℕ) (x : Wᵇ) :
    intervalRingPowMap hpow hπ hc hr hs n (algebraMap Wᵇ B x) =
      algebraMap _ B⟮n⟯ (boundedMap _ _ hπ _ _ hπ ψ⟮n⟯
        (fun a ↦ (hpow.ringSeminormNatRoot_frobeniusAlgHom_pow _ n a).le) x) :=
  intervalRingMap_algebraMap _ x

/-- **The map `Ψₙ` is isometric.** -/
@[simp]
theorem norm_intervalRingPowMap (n : ℕ) (x : B) :
    ‖intervalRingPowMap hpow hπ hc hr hs n x‖ = ‖x‖ :=
  norm_intervalRingMap (hpow.ringSeminormNatRoot_frobeniusAlgHom_pow _ n) x

variable {hpow hπ hc hr hs}

/-- The image of `πⁱ [a]` is `πⁱ [a ^ (qⁿ)]`. -/
@[simp]
theorem intervalRingPowMap_teichmullerMonomial (n : ℕ) (i : ℤ) (a : A) :
    intervalRingPowMap hpow hπ hc hr hs n (teichmullerMonomial hpow hπ hc hr hs i a) =
      t⟮n⟯ i (a ^ q ^ n) := by
  rw [intervalRingPowMap_def, intervalRingMap_teichmullerMonomial, frobeniusAlgHom_pow_apply]

/-- The image of `πⁱ V ^ k [a]` is the monomial `πⁱ⁺ᵏ [a ^ (qⁿ⁻ᵏ)]`, if `k ≤ n`. -/
theorem intervalRingPowMap_zpow_mul_boundedVerschiebung_pow {k n : ℕ} (hk : k ≤ n) (i : ℤ)
    (a : A) :
    intervalRingPowMap hpow hπ hc hr hs n
        (((u ^ i : Bˣ) : B) * algebraMap Wᵇ B ((V ^ k) (τ a))) =
      t⟮n⟯ (i + k) (a ^ q ^ (n - k)) := by
  rw [← intervalRingUniformizer_zpow_mul_boundedVerschiebung_pow, map_mul,
    map_intervalRingUniformizer_zpow, intervalRingPowMap_algebraMap]
  congr 2
  refine Subtype.ext ?_
  simp [map_verschiebung_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hk]

/-- **The larger ring contains the `qⁿ`-th roots of the coefficients**: every monomial `πⁱ [a]` for
the seminorm `f ^ (1 / qⁿ)` is in the image of `Ψₙ`. -/
theorem teichmullerMonomial_mem_range_intervalRingPowMap (n : ℕ) (i : ℤ) (a : A) :
    t⟮n⟯ i a ∈ (intervalRingPowMap hpow hπ hc hr hs n).range :=
  (AlgHom.mem_range _).2
    ⟨_, (intervalRingPowMap_zpow_mul_boundedVerschiebung_pow le_rfl (i - n) a).trans (by simp)⟩

/-- **Approximation by roots of monomials.** The finite sums of elements `xₖ`, for which `Ψₖ xₖ` is
a monomial, are dense in `B_[r,s]`. They can be chosen such that no term is larger than the sum. -/
theorem exists_norm_sub_sum_lt_and_intervalRingPowMap_eq_teichmullerMonomial (b : B) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (x : ℕ → B), ‖b - ∑ k ∈ Finset.range n, x k‖ < ε ∧
      (∀ k ∈ Finset.range n, ‖x k‖ ≤ ‖∑ j ∈ Finset.range n, x j‖) ∧
        ∀ k, ∃ (i : ℤ) (a : A), intervalRingPowMap hpow hπ hc hr hs k (x k) = t⟮k⟯ i a := by
  obtain ⟨N, n, a, hb⟩ := exists_norm_sub_sum_boundedVerschiebung_pow_lt b hε
  refine ⟨n, _, hb, fun k hk ↦ ?_, fun k ↦
    ⟨_, _, intervalRingPowMap_zpow_mul_boundedVerschiebung_pow le_rfl _ (a k)⟩⟩
  -- Under `Ψₙ`, all terms become monomials.
  have h (j : ℕ) (hj : j ∈ Finset.range n) :=
    intervalRingPowMap_zpow_mul_boundedVerschiebung_pow (hpow := hpow) (hπ := hπ) (hc := hc)
      (hr := hr) (hs := hs) (Finset.mem_range.1 hj).le (-N) (a j)
  rw [← norm_intervalRingPowMap hpow hπ hc hr hs n, h k hk,
    ← norm_intervalRingPowMap hpow hπ hc hr hs n (Finset.sum _ _), map_sum, Finset.sum_congr rfl h]
  exact norm_teichmullerMonomial_le_norm_sum_embedding
    (Nat.castEmbedding.trans (addLeftEmbedding (-N : ℤ))) (fun j ↦ a j ^ q ^ (n - j)) hk

/-- **Approximation by monomials for every coefficient algebra.** The image of every element of
`B_[r,s]` under `Ψₙ`, for some `n`, is close to a finite sum of monomials. If the `q`-th power map
of `A` is surjective, then no power map is needed, see `exists_norm_sub_sum_teichmullerMonomial_lt`.
The coefficients are chosen to be zero outside the set `S` of summation. -/
theorem exists_norm_intervalRingPowMap_sub_sum_teichmullerMonomial_lt (b : B) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (S : Finset ℤ) (d : ℤ → A), (∀ i ∉ S, d i = 0) ∧
      ‖intervalRingPowMap hpow hπ hc hr hs n b - ∑ i ∈ S, t⟮n⟯ i (d i)‖ < ε := by
  obtain ⟨N, n, a, hb⟩ := exists_norm_sub_sum_boundedVerschiebung_pow_lt b hε
  obtain ⟨d, hd, hsum⟩ := (Finset.range n).exists_sum_map_eq
    (Nat.castEmbedding.trans (addLeftEmbedding (-N : ℤ))) (fun k ↦ a k ^ q ^ (n - k)) 0 t⟮n⟯
  refine ⟨n, _, d, hd, ?_⟩
  rw [hsum]
  rwa [← norm_intervalRingPowMap hpow hπ hc hr hs n, map_sub, map_sum,
    Finset.sum_congr rfl fun k hk ↦ intervalRingPowMap_zpow_mul_boundedVerschiebung_pow
      (Finset.mem_range.1 hk).le _ _] at hb

/-! ### Compatibility with restriction and Frobenius -/

/-- `Ψₙ` commutes with restriction to the boundary circle. -/
theorem intervalRingPowMap_boundaryRestrict (n : ℕ)
    (x : IntervalRing hpow hπ hc hr (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < (q : ℝ) * r)) :
    intervalRingPowMap hpow hπ hc hr hr n (boundaryRestrict hpow hπ hc hr x) =
      boundaryRestrict (hpow.ringSeminormNatRoot (q ^ n)) hπ hc hr
        (intervalRingPowMap hpow hπ hc hr _ n x) :=
  intervalRingMap_boundaryRestrict _ x

/-- `Ψₙ` commutes with the Frobenius to the boundary circle. -/
theorem intervalRingPowMap_boundaryFrobenius (n : ℕ)
    (x : IntervalRing hpow hπ hc hr (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < (q : ℝ) * r)) :
    intervalRingPowMap hpow hπ hc hr hr n (boundaryFrobenius hpow hπ hc hr x) =
      boundaryFrobenius (hpow.ringSeminormNatRoot (q ^ n)) hπ hc hr
        (intervalRingPowMap hpow hπ hc hr _ n x) :=
  intervalRingMap_boundaryFrobenius _ x

end TauCeti.RamifiedWittVector
