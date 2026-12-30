/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.UpperTriangularCosets
public import TauCeti.RepresentationTheory.Whittaker.Model
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DominantWeight
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Polynomial.GaussianBinomial.Subsets

/-!
# Spherical Whittaker functions of `GLₙ`: Shintani's formula

Let `R` be a discrete valuation ring with uniformizer `ϖ`, finite residue field of `q` elements and
fraction field `K`, let `K₀ = GLₙ₊₁(R)`, and let `ψ` be an additive character of `K` that is trivial
on `R` but not on `ϖ⁻¹ R`. Let `ℓ` be a Whittaker functional of a representation `ρ` of `GLₙ₊₁(K)`
for `ψ`, and `v` a vector fixed by `K₀` on which the Hecke operators `T_j = [K₀ η_j K₀]`, with
`η_j = diag(ϖ, …, ϖ, 1, …, 1)`, act by `q^{j (n + 1 - j) / 2} e_j(z)` for a tuple `z` of units, the
Satake parameters of `v`. This file computes the Whittaker function `W_v(g) = ℓ (ρ g v)`:

`W_v(ϖ^λ) = δ^{1/2}(ϖ^λ) s_λ(z) ℓ(v)` for `λ₀ ≥ ⋯ ≥ λₙ`, and `W_v(ϖ^λ) = 0` for all other `λ`,

where `s_λ` is the Schur polynomial and `δ^{1/2}(ϖ^λ) = q^{∑ᵢ (2 i - n) λᵢ / 2}` the square root of
the modulus character of the upper triangular matrices. By the Iwasawa decomposition this gives
`W_v` everywhere. In particular `W_v` is determined by `W_v(1) = ℓ(v)`, so `ℓ(v) ≠ 0` for `ρ`
irreducible and `ℓ ≠ 0`, `v ≠ 0`: the function `W_v` can be normalized to have the value `1` at the
identity. This normalized function is the one in the unramified Rankin–Selberg integrals.

## The proof

If `u` is unitriangular with entries in `R` and `λ` is weakly decreasing, then `ϖ^λ u ϖ^{-λ}` has
entries in `R`, so `W_v(ϖ^λ u g) = W_v(ϖ^λ g)`. The double coset `K₀ η_j K₀` is the union of cosets
`u ϖ^{1_I} K₀` for the `j`-element sets `I` of coordinates, with `q^{inv(I)}` cosets for each `I`
(`HeckeRing.GLn.isCosetSystem_minusculeDiag_upperTriangular`). Hence

`W_{T_j v}(ϖ^λ) = ∑_I q^{inv(I)} W_v(ϖ^{λ + 1_I})`.

After division by `δ^{1/2}` the left side is `e_j(z) W_v(ϖ^λ)` and the powers of `q` disappear. This
is the dual Pieri rule for the Schur polynomials, which determines them
(`TauCeti.eq_zpow_detShift_smul_eval_diagramSchurPoly_smul`).

The coefficients are taken in an arbitrary commutative ring without zero divisors that contains a
unit `s` with `s² = q`; `s` plays the role of `q^{1/2}`.

## Main results

* `Representation.whittakerMap_apply_diagonal_zpow_eq_zero`: `W_v(ϖ^λ) = 0` unless `λ` is weakly
  decreasing.
* `Representation.whittakerMap_doubleCosetOperator_minusculeDiag_apply_diagonal_zpow`: the Hecke
  operators on spherical Whittaker functions.
* `Representation.whittakerMap_apply_diagonal_zpow_eq_diagramSchurPoly`: **Shintani's formula**;
  `Representation.whittakerMap_apply_diagonal_zpow_eq_diagramSchurPoly_shape`: the same for `λ` with
  nonnegative entries, in terms of the Schur polynomial of the Young diagram of `λ`.
* `Representation.whittakerMap_eq_zero_of_apply_eq_zero`: `W_v = 0` if `W_v(1) = 0`.
* `Representation.whittakerFunctional_apply_ne_zero`: `W_v(1) ≠ 0` for `ρ` irreducible.
* `Representation.whittakerFunctional_apply_smul_eq`: in an irreducible generic representation the
  spherical vectors with given Hecke eigenvalues are proportional.

## References

* T. Shintani, *On an explicit formula for class-1 Whittaker functions on `GLₙ` over `𝔓`-adic
  fields*, Proc. Japan Acad. 52 (1976), 180–182.
* W. Casselman, J. Shalika, *The unramified principal series of `p`-adic groups II: the Whittaker
  function*, Compositio Math. 41 (1980), 207–231.
* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 7.
-/

public section

open Finset HeckeRing.GLn IsLocalRing Matrix Module TauCeti TauCeti.UpperUnitriangularGroup

namespace Representation

variable {R K k V : Type*} [CommRing R] [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

/-! ### Shintani's formula -/

section CommRing

variable [CommRing k] [AddCommGroup V] [Module k V]
  {ρ : Representation k (GL (Fin (n + 1)) K) V} {ψ : AddChar K kˣ}

/-- If `ψ` is trivial on `R` and `λ` is weakly decreasing, then `W_v(ϖ^λ u g) = W_v(ϖ^λ g)` for `u`
unitriangular with entries in `R`: conjugation by `ϖ^λ` keeps the entries of `u` integral. -/
theorem whittakerMap_apply_diagonal_zpow_mul_map_mul (hπ : algebraMap R K ϖ = π)
    (hψ : ∀ x : R, ψ (algebraMap R K x) = 1) (ℓ : ρ.whittakerFunctionals ψ) (v : V)
    {l : Fin (n + 1) → ℤ} (hl : Antitone l) {γ : GL (Fin (n + 1)) R}
    (hγ : γ ∈ upperUnitriangularGroup (Fin (n + 1)) R) (g : GL (Fin (n + 1)) K) :
    (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal (fun i ↦ π ^ l i) *
        GeneralLinearGroup.map (algebraMap R K) γ * g) =
      (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal (fun i ↦ π ^ l i) * g) := by
  have hu : GeneralLinearGroup.map (algebraMap R K) γ ∈
      upperUnitriangularGroup (Fin (n + 1)) K :=
    mem_iff.2 ((mem_iff.1 hγ).map (algebraMap R K))
  have hsum : ∑ i : Fin n, ((π ^ l i.castSucc : Kˣ) : K) *
      GeneralLinearGroup.map (algebraMap R K) γ i.castSucc i.succ *
        (((π ^ l i.succ)⁻¹ : Kˣ) : K) =
      algebraMap R K (∑ i : Fin n, ϖ ^ (l i.castSucc - l i.succ).toNat * γ i.castSucc i.succ) := by
    rw [map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have h : ((l i.castSucc - l i.succ).toNat : ℤ) = l i.castSucc - l i.succ :=
      Int.toNat_of_nonneg (sub_nonneg.2 (hl i.castSucc_le_succ))
    rw [map_mul, map_pow, hπ, ← zpow_natCast, h, zpow_sub₀ π.ne_zero,
      GeneralLinearGroup.map_apply, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val]
    ring
  rw [whittakerMap_apply_diagonal_mul_mul ℓ v _ hu, hsum, hψ, Units.val_one, one_mul]

/-- **The support of a spherical Whittaker function on the torus.** If `v` is fixed by `GLₙ₊₁(R)`
and `ψ` is nontrivial on `ϖ⁻¹ R`, then `W_v(ϖ^λ) = 0` unless `λ` is weakly decreasing. -/
theorem whittakerMap_apply_diagonal_zpow_eq_zero [NoZeroDivisors k] (hπ : algebraMap R K ϖ = π)
    (hψ : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1) (ℓ : ρ.whittakerFunctionals ψ) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin (n + 1))).subtype) 1)
    {l : Fin (n + 1) → ℤ} (hl : ¬ Antitone l) :
    (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal fun i ↦ π ^ l i) = 0 := by
  obtain ⟨x, hx⟩ := hψ
  simp only [Fin.antitone_iff_succ_le, not_forall, not_le] at hl
  obtain ⟨i, hi⟩ := hl
  -- conjugation by `ϖ^l` turns the integral transvection `u` into the one with entry `ϖ⁻¹ x`
  let c : R := ϖ ^ (l i.succ - l i.castSucc - 1).toNat * x
  let u : upperUnitriangularGroup (Fin (n + 1)) K :=
    transvection i.castSucc_lt_succ (algebraMap R K c)
  have hu : (u : GL (Fin (n + 1)) K) ∈ integralGL R K (Fin (n + 1)) :=
    ⟨transvectionUnit i.castSucc_lt_succ.ne c, by
      rw [map_transvectionUnit, coe_transvection]⟩
  refine whittakerMap_apply_eq_zero ℓ (u := u)
    (mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv _ hu) ?_ ?_
  · rw [← coe_diagGLConj_apply]
    exact Subtype.property _
  · have h := DFunLike.congr_fun (adjacentChar_comp_diagGLConj (fun i ↦ π ^ l i) ψ 1) u
    rw [adjacentChar_transvection, MonoidHom.comp_apply, adjacentChar_apply] at h
    simp only [Pi.one_apply, one_mul, MulEquiv.coe_toMonoidHom, coe_diagGLConj_apply] at h
    rw [h]
    convert hx using 2
    have hc : ((l i.succ - l i.castSucc - 1).toNat : ℤ) = l i.succ - l i.castSucc - 1 :=
      Int.toNat_of_nonneg (by omega)
    rw [map_mul, map_pow, hπ, ← zpow_natCast, hc, ← mul_assoc]
    congr 1
    rw [← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← Units.val_mul, ← Units.val_inv_eq_inv_val,
      ← _root_.zpow_neg, ← _root_.zpow_add, ← _root_.zpow_add, ← _root_.zpow_neg_one]
    congr 2
    ring

/-- **The Hecke operators on a spherical Whittaker function.** Let `ψ` be trivial on `R`, let `v` be
fixed by `K₀ = GLₙ₊₁(R)`, and let `λ` be weakly decreasing. Then
`W_{T_j v}(ϖ^λ) = ∑_I q^{inv(I)} W_v(ϖ^{λ + 1_I})` for `T_j = [K₀ η_j K₀]`, where `I` runs over the
`j`-element sets of coordinates and `inv(I)` is the number of pairs `a < b` with `a ∈ I` and
`b ∉ I`. -/
theorem whittakerMap_doubleCosetOperator_minusculeDiag_apply_diagonal_zpow
    [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π)
    (hψ : ∀ x : R, ψ (algebraMap R K x) = 1) (ℓ : ρ.whittakerFunctionals ψ) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin (n + 1))).subtype) 1)
    {l : Fin (n + 1) → ℤ} (hl : Antitone l) {j : ℕ} (hj : j ≤ n + 1) :
    (whittakerMap ℓ (ρ.doubleCosetOperator (integralGL R K (Fin (n + 1)))
        (minusculeDiag π (n + 1) j) v)).val (GeneralLinearGroup.diagonal fun i ↦ π ^ l i) =
      ∑ I ∈ (univ : Finset (Fin (n + 1))).powersetCard j,
        (Nat.card (ResidueField R) : k) ^
            #({p | p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I} : Finset (Fin (n + 1) × Fin (n + 1))) *
          (whittakerMap ℓ v).val
            (GeneralLinearGroup.diagonal fun i ↦ π ^ (l i + if i ∈ I then 1 else 0)) := by
  have := Fintype.ofFinite (ResidueField R)
  set α : ResidueField R → R := Function.surjInv residue_surjective
  have hα : Function.Bijective (residue R ∘ α) := by
    rw [(Function.rightInverse_surjInv (residue_surjective (R := R))).comp_eq_id]
    exact Function.bijective_id
  -- the terms of the sum over upper triangular representatives depend only on the diagonal part
  have hterm (I : Finset (Fin (n + 1))) (c : Inversions I → ResidueField R) :
      (ℓ : Dual k V) (ρ (GeneralLinearGroup.diagonal fun i ↦ π ^ l i)
        (ρ (inversionUnipotent I (algebraMap R K ∘ α ∘ c) *
          GeneralLinearGroup.diagonal fun a ↦ if a ∈ I then π else 1) v)) =
      (whittakerMap ℓ v).val
        (GeneralLinearGroup.diagonal fun i ↦ π ^ (l i + if i ∈ I then 1 else 0)) := by
    have hdiag : GeneralLinearGroup.diagonal (fun i ↦ π ^ l i) *
        GeneralLinearGroup.diagonal (fun a ↦ if a ∈ I then π else 1) =
        GeneralLinearGroup.diagonal fun i ↦ π ^ (l i + if i ∈ I then 1 else 0) := by
      rw [← map_mul]
      congr 1 with i
      rw [Pi.mul_apply, _root_.zpow_add]
      split_ifs <;> simp
    rw [← whittakerMap_apply_apply, ← whittakerMap_apply_mul_right, ← mul_assoc,
      ← map_inversionUnipotent, whittakerMap_apply_diagonal_zpow_mul_map_mul hπ hψ ℓ v hl
        (inversionUnipotent_mem_upperUnitriangularGroup I (α ∘ c)), hdiag]
  rw [whittakerMap_apply_apply,
    doubleCosetOperator_minusculeDiag_apply_eq_sum_upperTriangular hϖ hπ hj hα ρ hv]
  simp only [map_sum, hterm]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Nat.cast_pow]

/-- The value of `W_v` at `ϖ^λ` for `λ = 0` is `ℓ v`. -/
private theorem whittakerMap_apply_diagonal_zpow_zero (ℓ : ρ.whittakerFunctionals ψ) (v : V) :
    (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal fun i ↦ π ^ (0 : Fin (n + 1) → ℤ) i) =
      (ℓ : Dual k V) v := by
  have h : (GeneralLinearGroup.diagonal fun i ↦ π ^ (0 : Fin (n + 1) → ℤ) i) = 1 := by
    rw [← map_one GeneralLinearGroup.diagonal]
    congr 1 with i
    simp
  rw [h, whittakerMap_apply_apply, map_one, one_apply_eq_self]

/-- Twice the number of inversions of `I` in terms of the exponents of the modulus character. -/
private theorem two_mul_card_filter_lt (I : Finset (Fin (n + 1))) :
    2 * (#({p | p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I} : Finset (Fin (n + 1) × Fin (n + 1))) : ℤ) =
      #I * (n + 1 - #I) + ∑ i ∈ I, ((n : ℤ) - 2 * i) := by
  have h := congrArg (Nat.cast (R := ℤ)) (card_filter_lt_mem_notMem_add_choose_two I)
  have hsum : ((∑ a ∈ I, (n + 1 - 1 - (a : ℕ)) : ℕ) : ℤ) = ∑ a ∈ I, ((n : ℤ) - a) := by
    push_cast
    exact sum_congr rfl fun a _ ↦ by omega
  have hchoose : 2 * ((#I).choose 2 : ℤ) = #I * (#I - 1) := by
    induction #I with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ih]
      push_cast
      ring
  rw [hsum, Nat.cast_add, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  linarith

/-- The powers of `s = q^{1/2}` in the Hecke recursion: with `δ^{-1/2}(ϖ^λ) = s^{∑ᵢ (n - 2 i) λᵢ}`,
adding `1_I` to `λ` multiplies it by `q^{inv(I)}`, up to a power of `s` depending only on `#I`. -/
private theorem pow_mul_zpow_add_indicator (s : kˣ) (l : Fin (n + 1) → ℤ)
    (I : Finset (Fin (n + 1))) :
    s ^ (#I * (n + 1 - #I)) * s ^ (∑ i : Fin (n + 1), ((n : ℤ) - 2 * i) *
        (l + fun i ↦ if i ∈ I then 1 else 0 : Fin (n + 1) → ℤ) i) =
      s ^ (∑ i : Fin (n + 1), ((n : ℤ) - 2 * i) * l i) * (s ^ 2) ^
        #({p | p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I} : Finset (Fin (n + 1) × Fin (n + 1))) := by
  have he : ∑ i : Fin (n + 1), ((n : ℤ) - 2 * i) *
      (l + fun i ↦ if i ∈ I then 1 else 0 : Fin (n + 1) → ℤ) i =
        ∑ i : Fin (n + 1), ((n : ℤ) - 2 * i) * l i + ∑ i ∈ I, ((n : ℤ) - 2 * i) := by
    simp [mul_add, sum_add_distrib]
  rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_add, ← _root_.zpow_add, he,
    Nat.cast_mul 2, Nat.cast_two, two_mul_card_filter_lt, Nat.cast_mul,
    Nat.cast_sub (card_finset_fin_le I)]
  congr 1
  push_cast
  ring

/-- **Shintani's formula for the spherical Whittaker function of `GLₙ₊₁`.** Let `ψ` be trivial on
`R` and not on `ϖ⁻¹ R`, let `ℓ` be a Whittaker functional for `ψ` and `v` a vector fixed by
`K₀ = GLₙ₊₁(R)`. Let `s² = q` be the size of the residue field, and suppose that `[K₀ η_j K₀]` acts
on `v` by `s^{j (n + 1 - j)} e_j(z)` for all `j ≤ n + 1`, so that `z` is the tuple of Satake
parameters of `v`. Then for every dominant weight `λ`, with last entry `m`,

`W_v(ϖ^λ) = s^{∑ᵢ (2 i - n) λᵢ} (z₀ ⋯ zₙ)^m s_μ(z) ℓ(v)`,

where `μ` is the Young diagram with rows `λᵢ - m`. For the other `λ` see
`Representation.whittakerMap_apply_diagonal_zpow_eq_zero`. -/
theorem whittakerMap_apply_diagonal_zpow_eq_diagramSchurPoly [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (ResidueField R)] [NoZeroDivisors k] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (hψ' : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1) (ℓ : ρ.whittakerFunctionals ψ) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin (n + 1))).subtype) 1)
    {s : kˣ} (hs : (s : k) ^ 2 = Nat.card (ResidueField R)) (z : Fin (n + 1) → kˣ)
    (hT : ∀ j ≤ n + 1, ρ.doubleCosetOperator (integralGL R K (Fin (n + 1)))
      (minusculeDiag π (n + 1) j) v =
        ((s : k) ^ (j * (n + 1 - j)) * (univ.val.map fun i ↦ (z i : k)).esymm j) • v)
    (l : DominantWeight (n + 1)) :
    (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i) =
      ((s ^ (∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * l.val i) * (∏ i, z i) ^ l.detShift : kˣ) : k) *
        MvPolynomial.eval (fun i ↦ (z i : k)) (diagramSchurPoly (n + 1) k l.detShiftShape) *
          (ℓ : Dual k V) v := by
  -- the normalized values `δ^{-1/2}(ϖ^λ) W_v(ϖ^λ)`
  let e (l : Fin (n + 1) → ℤ) : ℤ := ∑ i : Fin (n + 1), ((n : ℤ) - 2 * i) * l i
  let f (l : Fin (n + 1) → ℤ) : k :=
    ((s ^ e l : kˣ) : k) * (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal fun i ↦ π ^ l i)
  have hf (l : Fin (n + 1) → ℤ) (hl : ¬ Antitone l) : f l = 0 := by
    simp only [f]
    rw [whittakerMap_apply_diagonal_zpow_eq_zero hπ hψ' ℓ hv hl, mul_zero]
  have key := eq_zpow_detShift_smul_eval_diagramSchurPoly_smul hf z (fun l j hj ↦ ?_) l
  · have hf0 : f 0 = (ℓ : Dual k V) v := by
      simp only [f, e]
      rw [whittakerMap_apply_diagonal_zpow_zero]
      simp
    have he : (∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * l.val i) = - e l.val := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [hf0, Units.smul_def, smul_eq_mul, smul_eq_mul] at key
    rw [he, _root_.zpow_neg, Units.val_mul, mul_assoc, mul_assoc, ← key, Units.inv_mul_cancel_left]
  · have hrec := whittakerMap_doubleCosetOperator_minusculeDiag_apply_diagonal_zpow hϖ hπ hψ ℓ hv
      l.antitone hj
    rw [hT j hj, whittakerMap_apply_apply, map_smul, map_smul, ← whittakerMap_apply_apply,
      smul_eq_mul] at hrec
    refine (Units.mul_right_inj (s ^ (j * (n + 1 - j)))).1 ?_
    have hz : MvPolynomial.eval (fun i ↦ (z i : k)) (MvPolynomial.esymm (Fin (n + 1)) k j) =
        (univ.val.map fun i ↦ (z i : k)).esymm j := by
      rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin (n + 1)) k]
      exact (DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval _) _).symm
    calc ((s ^ (j * (n + 1 - j)) : kˣ) : k) * (MvPolynomial.eval (fun i ↦ (z i : k))
            (MvPolynomial.esymm (Fin (n + 1)) k j) • f l.val)
        = ((s ^ e l.val : kˣ) : k) * ((s : k) ^ (j * (n + 1 - j)) *
            (univ.val.map fun i ↦ (z i : k)).esymm j *
              (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i)) := by
          rw [hz, Units.val_pow_eq_pow_val, smul_eq_mul]
          ring
      _ = _ := by
          rw [hrec, mul_sum, mul_sum]
          refine sum_congr rfl fun I hI ↦ ?_
          have h := congrArg Units.val (pow_mul_zpow_add_indicator s l.val I)
          rw [(mem_powersetCard.1 hI).2] at h
          rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val (s ^ 2),
            Units.val_pow_eq_pow_val s 2, hs] at h
          rw [← mul_assoc, ← h, mul_assoc]
          -- the right side is `s ^ _ * f (λ + 1_I)`; unfold `f` and the sum of functions there
          rfl

/-- **Shintani's formula for polynomial weights**: if `λ` has nonnegative entries, then
`W_v(ϖ^λ) = s^{∑ᵢ (2 i - n) λᵢ} s_λ(z) ℓ(v)`, with the hypotheses of
`Representation.whittakerMap_apply_diagonal_zpow_eq_diagramSchurPoly`. -/
theorem whittakerMap_apply_diagonal_zpow_eq_diagramSchurPoly_shape [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (ResidueField R)] [NoZeroDivisors k] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (hψ' : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1) (ℓ : ρ.whittakerFunctionals ψ) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin (n + 1))).subtype) 1)
    {s : kˣ} (hs : (s : k) ^ 2 = Nat.card (ResidueField R)) (z : Fin (n + 1) → kˣ)
    (hT : ∀ j ≤ n + 1, ρ.doubleCosetOperator (integralGL R K (Fin (n + 1)))
      (minusculeDiag π (n + 1) j) v =
        ((s : k) ^ (j * (n + 1 - j)) * (univ.val.map fun i ↦ (z i : k)).esymm j) • v)
    {l : DominantWeight (n + 1)} (hl : l.IsPolynomial) :
    (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i) =
      ((s ^ (∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * l.val i) : kˣ) : k) *
        MvPolynomial.eval (fun i ↦ (z i : k)) (diagramSchurPoly (n + 1) k l.shape) *
          (ℓ : Dual k V) v := by
  rw [whittakerMap_apply_diagonal_zpow_eq_diagramSchurPoly hϖ hπ hψ hψ' ℓ hv hs z hT,
    eval_diagramSchurPoly_shape hl, Units.val_mul]
  simp only [mul_assoc]

end CommRing

/-! ### Spherical Whittaker functions are determined by their value at the identity -/

section Field

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] [Field k]
  [AddCommGroup V] [Module k V] {ρ : Representation k (GL (Fin (n + 1)) K) V} {ψ : AddChar K kˣ}

/-- If `ψ : K → kˣ` is trivial on `R` but not on `ϖ⁻¹ R`, then the characteristic of `k` is not that
of the residue field of `R`. -/
private theorem natCast_card_residueField_ne_zero (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (hψ' : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1) :
    (Nat.card (ResidueField R) : k) ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := hψ'
  have := Fintype.ofFinite (ResidueField R)
  obtain ⟨p, _, m, hp, hcard⟩ := FiniteField.card' (ResidueField R)
  rw [Nat.card_eq_fintype_card, hcard] at h
  have := Fact.mk hp
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using h)
  -- `ϖ` divides `q = p ^ m`, so `ψ (ϖ⁻¹ x) ^ q = 1`; in characteristic `p` then `ψ (ϖ⁻¹ x) = 1`
  obtain ⟨r, hr⟩ : ϖ ∣ ((p ^ (m : ℕ) : ℕ) : R) := by
    rw [← hϖ.residue_eq_zero_iff_dvd, map_natCast, ← hcard, Nat.cast_card_eq_zero]
  have hpow : ψ ((π : K)⁻¹ * algebraMap R K x) ^ p ^ (m : ℕ) = 1 := by
    have hmul : p ^ (m : ℕ) • ((π : K)⁻¹ * algebraMap R K x) = algebraMap R K (r * x) := by
      rw [nsmul_eq_mul, ← map_natCast (algebraMap R K), hr, map_mul, map_mul, hπ]
      field_simp
    rw [← AddChar.map_nsmul_eq_pow, hmul, hψ]
  have : ExpChar k p := .prime hp
  have h1 := congrArg Units.val hpow
  rw [Units.val_pow_eq_pow_val, Units.val_one, ← mul_one (p ^ (m : ℕ)),
    ExpChar.pow_prime_pow_mul_eq_one_iff, pow_one] at h1
  exact hx (Units.val_eq_one.1 h1)

variable [IsFractionRing R K]

/-- **A spherical Whittaker function is determined by its value at the identity.** Let `ψ` be
trivial on `R` and not on `ϖ⁻¹ R`, and let `v` be fixed by `K₀ = GLₙ₊₁(R)` and an eigenvector of the
Hecke operators `[K₀ η_j K₀]`. If `W_v(1) = ℓ(v)` is zero, then `W_v = 0`. -/
theorem whittakerMap_eq_zero_of_apply_eq_zero (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (hψ' : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1) (ℓ : ρ.whittakerFunctionals ψ) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin (n + 1))).subtype) 1)
    (hT : ∀ j ≤ n + 1, ∃ c : k, ρ.doubleCosetOperator (integralGL R K (Fin (n + 1)))
      (minusculeDiag π (n + 1) j) v = c • v)
    (h0 : (ℓ : Dual k V) v = 0) : whittakerMap ℓ v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact map_zero _
  choose! c hc using hT
  -- the last eigenvalue is that of the scalar matrix `π`, and is nonzero
  have hcn : c (n + 1) ≠ 0 := by
    intro hc0
    have hsys := (Subgroup.isCosetSystem_one
      (integralGL R K (Fin (n + 1)))).mul_left_of_mem_normalizer
        (Subgroup.center_le_normalizer _ (minusculeDiag_self_mem_center π (n + 1)))
    rw [mul_one] at hsys
    have h := hc (n + 1) le_rfl
    rw [doubleCosetOperator_apply_eq_finsum_of_isCosetSystem hsys hv, finsum_unique, hc0,
      zero_smul] at h
    exact hv0 (by simpa using congrArg (ρ (minusculeDiag π (n + 1) (n + 1))⁻¹) h)
  have htorus (l : Fin (n + 1) → ℤ) :
      (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal fun i ↦ π ^ l i) = 0 := by
    by_cases hl : Antitone l
    swap
    · exact whittakerMap_apply_diagonal_zpow_eq_zero hπ hψ' ℓ hv hl
    refine eq_zero_of_forall_smul_eq_sum_powersetCard
      (f := fun l ↦ (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal fun i ↦ π ^ l i))
      (fun l hl ↦ whittakerMap_apply_diagonal_zpow_eq_zero hπ hψ' ℓ hv hl) (c := c)
      ((IsUnit.mk0 _ hcn).isSMulRegular k)
      (a := fun I ↦ (Nat.card (ResidueField R) : k) ^
        #({p | p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I} : Finset (Fin (n + 1) × Fin (n + 1))))
      (fun _ _ ↦ ?_) (fun l j hj ↦ ?_) ?_ ⟨l, hl⟩
    · exact (IsUnit.mk0 _ (natCast_card_residueField_ne_zero hϖ hπ hψ hψ')).pow _
    · have hrec := whittakerMap_doubleCosetOperator_minusculeDiag_apply_diagonal_zpow hϖ hπ hψ ℓ
        hv l.antitone hj
      rw [hc j hj, whittakerMap_apply_apply, map_smul, map_smul, ← whittakerMap_apply_apply] at hrec
      exact hrec
    · rw [whittakerMap_apply_diagonal_zpow_zero, h0]
  refine Subtype.ext (funext fun g ↦ ?_)
  obtain ⟨u, hu, l, κ, hκ, rfl⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hπ g
  rw [mul_assoc, whittakerMap_apply_mul_left ℓ v hu, whittakerMap_apply_mul_right,
    mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv κ hκ, htorus, mul_zero,
    ZeroMemClass.coe_zero, Pi.zero_apply]

/-- **A Whittaker functional does not vanish on the spherical vector.** Let `ρ` be irreducible and
`ℓ` a nonzero Whittaker functional. If `v ≠ 0` is fixed by `K₀ = GLₙ₊₁(R)` and is an eigenvector
of the Hecke operators `[K₀ η_j K₀]`, then `ℓ v ≠ 0`. So `v` can be rescaled so that
`W_v(1) = 1`. -/
theorem whittakerFunctional_apply_ne_zero [ρ.IsIrreducible] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (hψ' : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1) {ℓ : ρ.whittakerFunctionals ψ}
    (hℓ : ℓ ≠ 0) {v : V} (hv0 : v ≠ 0)
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin (n + 1))).subtype) 1)
    (hT : ∀ j ≤ n + 1, ∃ c : k, ρ.doubleCosetOperator (integralGL R K (Fin (n + 1)))
      (minusculeDiag π (n + 1) j) v = c • v) : (ℓ : Dual k V) v ≠ 0 := fun h ↦
  hv0 ((map_eq_zero_iff _ (whittakerMap_injective hℓ)).1
    (whittakerMap_eq_zero_of_apply_eq_zero hϖ hπ hψ hψ' ℓ hv hT h))

/-- **Uniqueness of the spherical vector with given Hecke eigenvalues.** Let `ρ` be irreducible
and generic. Two vectors `v` and `v'` fixed by `K₀ = GLₙ₊₁(R)` on which the Hecke operators
`[K₀ η_j K₀]` act by the same scalars are proportional: `ℓ(v') v = ℓ(v) v'` for every Whittaker
functional `ℓ`. -/
theorem whittakerFunctional_apply_smul_eq [ρ.IsIrreducible] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (hψ' : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1) (ℓ : ρ.whittakerFunctionals ψ)
    {v v' : V} (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin (n + 1))).subtype) 1)
    (hv' : v' ∈ weightSpace (ρ.comp (integralGL R K (Fin (n + 1))).subtype) 1) {c : ℕ → k}
    (hT : ∀ j ≤ n + 1, ρ.doubleCosetOperator (integralGL R K (Fin (n + 1)))
      (minusculeDiag π (n + 1) j) v = c j • v)
    (hT' : ∀ j ≤ n + 1, ρ.doubleCosetOperator (integralGL R K (Fin (n + 1)))
      (minusculeDiag π (n + 1) j) v' = c j • v') :
    (ℓ : Dual k V) v' • v = (ℓ : Dual k V) v • v' := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  rw [← sub_eq_zero]
  by_contra hne
  refine whittakerFunctional_apply_ne_zero hϖ hπ hψ hψ' hℓ hne
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hv'))
    (fun j hj ↦ ⟨c j, ?_⟩) ?_
  · rw [map_sub, map_smul, map_smul, hT j hj, hT' j hj, smul_comm, smul_comm _ (c j), ← smul_sub]
  · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

end Field

end Representation
