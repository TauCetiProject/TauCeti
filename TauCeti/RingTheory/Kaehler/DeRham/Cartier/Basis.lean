/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
import Mathlib.Algebra.CharP.Invertible
import TauCeti.RingTheory.Kaehler.DeRham.Coordinates
import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# The Cartier isomorphism in a basis of exact differentials

Let `S` be a reduced algebra of characteristic `p` over a ring `R`. Suppose that `Ω[S⁄R]` has a
basis of exact differentials `db_i`, possibly infinite, and that every element of `S` with zero
differential is a `p`-th power. This file proves that the inverse Cartier operator

`C⁻¹ : ⋀_S Ω[S⁄R] → H(⋀_S Ω[S⁄R])`, `a ↦ [a ^ p]`, `db ↦ [b ^ (p - 1) db]`

is bijective. The case of a field is in `TauCeti.RingTheory.Kaehler.DeRham.Cartier.Field`.

## Main results

* `TauCeti.KaehlerDeRham.bijective_inverseCartier_of_basis`: the Cartier isomorphism for a reduced
  ring with a basis of exact differentials.

## Implementation notes

Let `∂_i` be the derivations dual to the basis `db_i`. The logarithmic derivations `θ_j = b_j ∂_j`
commute and satisfy `θ_j ^ p = θ_j`. So their Lie derivatives `L_j` commute, satisfy `L_j ^ p =
L_j`, and commute with `d`. By the Cartan formula, `1 - L_j ^ (p - 1)` changes a closed form by an
exact one, and its image is killed by `L_j`. All but finitely many `L_j` kill a given form. So every
closed form is cohomologous to a form killed by all the `L_j`.

The operator `L_j` applies `θ_j` to the coefficient of `db_s`, and adds the coefficient itself if
`j ∈ s`. So the coefficients `g_s` of a form killed by all the `L_j` satisfy `θ_j g_s = -g_s` for
`j ∈ s` and `θ_j g_s = 0` for `j ∉ s`. Since `S` is reduced, the `b_i` are not zero divisors, and it
follows that `g_s = (∏_{i ∈ s} b_i) ^ (p - 1) h_s` with `d h_s = 0`. Then `h_s` is a `p`-th power.
These are the forms that represent the values of `C⁻¹`. The same operators show that such a form is
exact only if it is zero.

In the polynomial case (`TauCeti.KaehlerDeRham.mvPolynomialCohomologyBasis`) the same operators are
diagonal in a basis over the base ring.

## References

* P. Cartier, *Une nouvelle opération sur les formes différentielles*, C. R. Acad. Sci. Paris
  **244** (1957), 426–428.
* N. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  Theorem 7.2.
* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2.
-/

public section

open KaehlerDifferential CliffordAlgebra

namespace TauCeti.KaehlerDeRham

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {B : Module.Basis ι S Ω[S⁄R]} {b : ι → S}

/-! ### Logarithmic Lie derivatives -/

variable (B b) in
/-- The Lie derivative along the logarithmic derivation `b_j ∂_j`. -/
private noncomputable abbrev logOp (j : ι) : Module.End R (ExteriorAlgebra S Ω[S⁄R]) :=
  (b j • B.dualDerivation j).deRhamLieDeriv (b j • B.dualDerivation j).D_apply_algebraMap_eq_zero

/-- All but finitely many logarithmic Lie derivatives kill a given form. -/
private theorem exists_finset_logOp_eq_zero (z : ExteriorAlgebra S Ω[S⁄R]) :
    ∃ T : Finset ι, ∀ j ∉ T, logOp B b j z = 0 := by
  classical
  induction z using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a =>
    exact ⟨(B.repr (D R S a)).support, fun j hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]⟩
  | ι_D a =>
    exact ⟨(B.repr (D R S a)).support, fun j hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]⟩
  | mul x y hx hy =>
    obtain ⟨T, hT⟩ := hx
    obtain ⟨T', hT'⟩ := hy
    refine ⟨T ∪ T', fun j hj ↦ ?_⟩
    rw [Finset.mem_union, not_or] at hj
    rw [Derivation.deRhamLieDeriv_mul, hT j hj.1, hT' j hj.2, zero_mul, mul_zero, add_zero]
  | add x y hx hy =>
    obtain ⟨T, hT⟩ := hx
    obtain ⟨T', hT'⟩ := hy
    refine ⟨T ∪ T', fun j hj ↦ ?_⟩
    rw [Finset.mem_union, not_or] at hj
    rw [map_add, hT j hj.1, hT' j hj.2, add_zero]

private theorem commute_logOp (hB : ∀ i, D R S (b i) = B i) (i j : ι) :
    Commute (logOp B b i) (logOp B b j) := by
  refine LinearMap.ext (Derivation.commute_deRhamLieDeriv_of_lie_eq_zero _ _ ?_)
  classical
  refine Derivation.ext_of_kaehlerD_eq_basis hB fun k ↦ ?_
  simp only [Derivation.commutator_apply, smul_apply, smul_eq_mul,
    B.dualDerivation_apply_of_kaehlerD_eq hB]
  split_ifs <;> simp_all [B.dualDerivation_apply_of_kaehlerD_eq hB]

section CharP

variable (p : ℕ) [hp : Fact p.Prime] [CharP S p]

private theorem logOp_pow (hB : ∀ i, D R S (b i) = B i) (j : ι) :
    logOp B b j ^ p = logOp B b j := by
  have : ExpChar S p := .prime hp.out
  rw [← Derivation.deRhamLieDeriv_pPow]
  exact Derivation.deRhamLieDeriv_congr _ _ (Derivation.pPow_smul_dualDerivation hB p j)

include p hp in
/-- **Projection onto the forms killed by the logarithmic Lie derivatives.** For every form `z`
there is an additive operator `Q` commuting with `d` which fixes the forms killed by all the `L_j`,
changes closed forms by exact forms, and sends `z` to a form killed by all the `L_j`. -/
private theorem exists_projection (hB : ∀ i, D R S (b i) = B i) (z : ExteriorAlgebra S Ω[S⁄R]) :
    ∃ Q : Module.End R (ExteriorAlgebra S Ω[S⁄R]),
      (∀ y, extDeriv R S (Q y) = Q (extDeriv R S y)) ∧
      (∀ y, (∀ j, logOp B b j y = 0) → Q y = y) ∧
      (∀ y, extDeriv R S y = 0 → y - Q y ∈ LinearMap.range (extDeriv R S)) ∧
      ∀ j, logOp B b j (Q z) = 0 := by
  classical
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  obtain ⟨T, hT⟩ := exists_finset_logOp_eq_zero (B := B) (b := b) z
  suffices H : ∀ T' : Finset ι, ∃ Q : Module.End R (ExteriorAlgebra S Ω[S⁄R]),
      (∀ y, extDeriv R S (Q y) = Q (extDeriv R S y)) ∧
      (∀ y, (∀ j, logOp B b j y = 0) → Q y = y) ∧
      (∀ y, extDeriv R S y = 0 → y - Q y ∈ LinearMap.range (extDeriv R S)) ∧
      (∀ j, Commute (logOp B b j) Q) ∧ ∀ j ∈ T', logOp B b j * Q = 0 by
    obtain ⟨Q, h₁, h₂, h₃, h₄, h₅⟩ := H T
    refine ⟨Q, h₁, h₂, h₃, fun j ↦ ?_⟩
    by_cases hj : j ∈ T
    · exact LinearMap.congr_fun (h₅ j hj) z
    · have := LinearMap.congr_fun (h₄ j).eq z
      simpa [hT j hj] using this
  intro T'
  induction T' using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, by simp, fun j ↦ Commute.one_right _, by simp⟩
  | insert k T' _ ih =>
    obtain ⟨Q, h₁, h₂, h₃, h₄, h₅⟩ := ih
    refine ⟨Q * (1 - logOp B b k ^ (p - 1)), fun y ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_,
      fun j ↦ ?_, fun j hj ↦ ?_⟩
    · simp [h₁, Derivation.extDeriv_deRhamLieDeriv_pow]
    · have hk : (logOp B b k ^ (p - 1)) y = 0 := by
        rw [← Nat.sub_one_add_one hp1, pow_succ, mul_apply_eq_comp, hy k, map_zero]
      simp [hk, h₂ y hy]
    · -- By the Cartan formula `L_k y` is exact, hence so is `L_k ^ (p - 1) y`.
      have hex : (logOp B b k ^ (p - 1)) y ∈ LinearMap.range (extDeriv R S) :=
        Derivation.deRhamLieDeriv_pow_mem_range_extDeriv _ hp1 hy
      have hy' : extDeriv R S ((1 - logOp B b k ^ (p - 1)) y) = 0 := by
        simp [Derivation.extDeriv_deRhamLieDeriv_pow, hy]
      have := add_mem (h₃ _ hy') hex
      rwa [LinearMap.sub_apply, one_apply_eq_self, sub_right_comm, sub_add_cancel] at this
    · exact (h₄ j).mul_right
        ((Commute.one_right _).sub_right ((commute_logOp hB j k).pow_right _))
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · have : logOp B b j * (1 - logOp B b j ^ (p - 1)) = 0 := by
          rw [mul_sub, mul_one, mul_pow_sub_one hp.out.ne_zero, logOp_pow p hB, sub_self]
        rw [← mul_assoc, (h₄ j).eq, mul_assoc, this, mul_zero]
      · rw [← mul_assoc, h₅ j hj, zero_mul]

/-! ### Coefficients of the forms killed by the logarithmic Lie derivatives -/

/-- If `db` is part of a basis of `Ω[S⁄R]` and `S` is reduced, then `b` is not a zero divisor:
if `a b = 0`, then `a ^ 2 db = a d(a b) - a b da = 0`. -/
private theorem isLeftRegular_of_D_eq_basis [IsReduced S] (hB : ∀ i, D R S (b i) = B i) (i : ι) :
    IsLeftRegular (b i) := by
  refine isLeftRegular_iff_right_eq_zero_of_mul.mpr fun a ha ↦ ?_
  have h : (a * a) • B i = 0 := by
    have h' : b i • D R S a + a • B i = 0 := by rw [← hB, ← Derivation.leibniz, ha, map_zero]
    rw [mul_smul, eq_neg_of_add_eq_zero_right h', smul_neg, smul_smul, mul_comm a, ha, zero_smul,
      neg_zero]
  have h' := congrArg (B.repr · i) h
  simpa using h'

/-- If `b ∂_b g = -g`, then `g = b ^ (p - 1) h` with `∂_b h = 0`. -/
private theorem exists_eq_pow_mul_of_mul_apply_eq_neg {δ : Derivation R S S} {x g : S}
    (hx : IsLeftRegular x) (hδ : δ x = 1) (hg : x * δ g = -g) :
    ∃ h, g = x ^ (p - 1) * h ∧ δ h = 0 := by
  -- If `g = x ^ m h`, then `x ∂ h = -(m + 1) h`, so `x` divides `h` as long as `m + 1 < p`.
  have key (m : ℕ) (h : S) (hm : g = x ^ m * h) : x * δ h = -((m + 1 : ℕ) * h) := by
    refine hx.pow m ?_
    have h₁ : x * (x ^ m * δ h + h * (m * x ^ (m - 1))) = -(x ^ m * h) := by
      simpa [hm, Derivation.leibniz, Derivation.leibniz_pow, hδ, nsmul_eq_mul] using hg
    have h₂ : x * (m * x ^ (m - 1)) = m * x ^ m := by
      rcases m with _ | m
      · simp
      · rw [Nat.add_sub_cancel]; ring
    dsimp only
    push_cast
    linear_combination h₁ - h * h₂
  have hdiv (m : ℕ) (hm : m ≤ p - 1) : ∃ h, g = x ^ m * h := by
    induction m with
    | zero => exact ⟨g, by simp⟩
    | succ m ih =>
      obtain ⟨h, hh⟩ := ih (by lia)
      obtain ⟨u, hu⟩ := (CharP.isUnit_natCast_iff (R := S) hp.out (n := m + 1)).mpr
        (Nat.not_dvd_of_pos_of_lt m.succ_pos (by lia))
      have hk := key m h hh
      rw [← hu] at hk
      refine ⟨-(↑u⁻¹ * δ h), ?_⟩
      rw [hh]
      linear_combination x ^ m * ↑u⁻¹ * hk - x ^ m * h * u.inv_mul
  obtain ⟨h, hh⟩ := hdiv _ le_rfl
  refine ⟨h, hh, hx ?_⟩
  have hk := key _ h hh
  rw [Nat.sub_add_cancel hp.out.one_le, CharP.cast_eq_zero, zero_mul, neg_zero] at hk
  simpa using hk

/-- If `b_j ∂_j g` is `-g` for `j ∈ s` and zero for `j ∉ s`, then `g = (∏_{i ∈ s} b_i) ^ (p - 1) h`
with `dh = 0`. -/
private theorem exists_eq_prod_pow_mul [DecidableEq ι] [IsReduced S]
    (hB : ∀ i, D R S (b i) = B i) (s : Finset ι) {g : S}
    (hg : ∀ j, b j * B.dualDerivation j g = if j ∈ s then -g else 0) :
    ∃ h, g = (∏ i ∈ s, b i) ^ (p - 1) * h ∧ D R S h = 0 := by
  have hreg := isLeftRegular_of_D_eq_basis hB
  induction s using Finset.induction_on generalizing g with
  | empty =>
    refine ⟨g, by simp, B.ext_elem fun j ↦ ?_⟩
    have : B.dualDerivation j g = 0 := hreg j (by simpa using hg j)
    simpa using this
  | insert k s hk ih =>
    obtain ⟨g', rfl, hg'⟩ := exists_eq_pow_mul_of_mul_apply_eq_neg p (hreg k)
      (by simp [hB] : B.dualDerivation k (b k) = 1) (by simpa using hg k)
    obtain ⟨h, rfl, hh⟩ := ih (g := g') fun j ↦ by
      rcases eq_or_ne j k with rfl | hjk
      · simp [hg', hk]
      · refine (hreg k).pow (p - 1) ?_
        have hkj : B.dualDerivation j (b k) = 0 := by simp [hB, hjk.symm]
        have := hg j
        rw [Derivation.leibniz, Derivation.leibniz_pow, hkj, smul_zero, smul_zero, smul_zero,
          add_zero] at this
        simp only [smul_eq_mul, Finset.mem_insert, hjk, false_or] at this
        dsimp only
        rw [mul_left_comm, this]
        split_ifs <;> simp
    exact ⟨h, by rw [Finset.prod_insert hk, mul_pow, mul_assoc], hh⟩

section Basis

variable [LinearOrder ι]

omit hp [CharP S p] in
/-- The logarithmic Lie derivative `L_j` multiplies `db_s` by `1` if `j ∈ s`, and by `0` if not. -/
private theorem logOp_basis (hB : ∀ i, D R S (b i) = B i) (j : ι) (s : Finset ι) :
    logOp B b j (B.ExteriorAlgebra s) = if j ∈ s then B.ExteriorAlgebra s else 0 := by
  have h (l : List ι) : logOp B b j (l.map fun i ↦ ExteriorAlgebra.ι S (B i)).prod =
      l.count j • (l.map fun i ↦ ExteriorAlgebra.ι S (B i)).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi : logOp B b j (ExteriorAlgebra.ι S (B i)) =
          (if i = j then 1 else 0 : ℕ) • ExteriorAlgebra.ι S (B i) := by
        rw [← hB, Derivation.deRhamLieDeriv_ι, Derivation.kaehlerLieDeriv_D]
        split_ifs with hij
        · subst hij; simp [hB]
        · simp [hB, hij]
      rw [List.map_cons, List.prod_cons, Derivation.deRhamLieDeriv_mul, hi, ih, List.count_cons,
        add_smul, smul_mul_assoc, mul_smul_comm, add_comm]
      simp
  rw [B.exteriorAlgebra_eq_prod_map_sort, List.map_map]
  refine (h _).trans ?_
  split_ifs with hj
  · rw [List.count_eq_one_of_mem (s.sort_nodup _) ((s.mem_sort _).mpr hj), one_smul]; rfl
  · rw [List.count_eq_zero_of_not_mem fun h' ↦ hj ((s.mem_sort _).mp h'), zero_smul]

omit hp [CharP S p] in
/-- The coefficient of `L_j z` at `db_s` is `b_j ∂_j z_s + z_s` if `j ∈ s`, and `b_j ∂_j z_s` if
not. -/
private theorem repr_logOp (hB : ∀ i, D R S (b i) = B i) (z : ExteriorAlgebra S Ω[S⁄R]) (j : ι)
    (s : Finset ι) : B.ExteriorAlgebra.repr (logOp B b j z) s =
      b j * B.dualDerivation j (B.ExteriorAlgebra.repr z s) +
        if j ∈ s then B.ExteriorAlgebra.repr z s else 0 := by
  obtain ⟨c, rfl⟩ := B.ExteriorAlgebra.repr.symm.surjective z
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    simp only [map_add, add_apply, hc, hc', mul_add]
    split_ifs <;> ring
  | single t a =>
    rw [Module.Basis.repr_symm_single, Derivation.deRhamLieDeriv_smul, logOp_basis hB]
    rcases eq_or_ne t s with rfl | hts
    · split_ifs <;> simp [add_comm]
    · split_ifs <;> simp [hts]

/-- The coefficients of a form killed by all the `L_j` are `(∏_{i ∈ s} b_i) ^ (p - 1) h_s` with
`d h_s = 0`. -/
private theorem exists_repr_eq_of_logOp_eq_zero [IsReduced S] (hB : ∀ i, D R S (b i) = B i)
    {z : ExteriorAlgebra S Ω[S⁄R]} (hz : ∀ j, logOp B b j z = 0) (s : Finset ι) :
    ∃ h, B.ExteriorAlgebra.repr z s = (∏ i ∈ s, b i) ^ (p - 1) * h ∧ D R S h = 0 := by
  refine exists_eq_prod_pow_mul p hB s fun j ↦ ?_
  have h := repr_logOp hB z j s
  rw [hz j, map_zero, zero_apply, eq_comm, add_eq_zero_iff_eq_neg] at h
  rw [h]
  split_ifs <;> simp

/-- A form with coefficients `(∏_{i ∈ s} b_i) ^ (p - 1) h_s`, where `d h_s = 0`, is killed by all
the `L_j`. -/
private theorem logOp_eq_zero_of_repr_eq (hB : ∀ i, D R S (b i) = B i)
    {z : ExteriorAlgebra S Ω[S⁄R]} (hz : ∀ s, ∃ h, B.ExteriorAlgebra.repr z s =
      (∏ i ∈ s, b i) ^ (p - 1) * h ∧ D R S h = 0) (j : ι) : logOp B b j z = 0 := by
  have hP (s : Finset ι) : b j * B.dualDerivation j (∏ i ∈ s, b i) =
      if j ∈ s then ∏ i ∈ s, b i else 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
        mul_left_comm, ih, B.dualDerivation_apply_of_kaehlerD_eq hB]
      rcases eq_or_ne j k with rfl | hjk
      · simp [hk]
      · simp [hjk, hjk.symm]
  refine B.ExteriorAlgebra.ext_elem fun s ↦ ?_
  obtain ⟨h, hs, hh⟩ := hz s
  have hh' : B.dualDerivation j h = 0 := by simp [hh]
  have hp1 : ((p - 1 : ℕ) : S) + 1 = 0 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hp.out.one_le, CharP.cast_eq_zero]
  rw [repr_logOp hB, hs, Derivation.leibniz, hh', Derivation.leibniz_pow, map_zero, zero_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, zero_add]
  have hpow : (∏ i ∈ s, b i) ^ (p - 1 - 1) * (∏ i ∈ s, b i) = (∏ i ∈ s, b i) ^ (p - 1) :=
    pow_sub_one_mul (Nat.sub_ne_zero_of_lt hp.out.one_lt) _
  have := hP s
  split_ifs at this ⊢
  · linear_combination h * (p - 1 : ℕ) * (∏ i ∈ s, b i) ^ (p - 1 - 1) * this +
      h * (p - 1 : ℕ) * hpow + (∏ i ∈ s, b i) ^ (p - 1) * h * hp1
  · linear_combination h * (p - 1 : ℕ) * (∏ i ∈ s, b i) ^ (p - 1 - 1) * this

include p hp in
/-- A form killed by all the `L_j` is closed. -/
private theorem extDeriv_eq_zero_of_logOp_eq_zero [IsReduced S] (hB : ∀ i, D R S (b i) = B i)
    {z : ExteriorAlgebra S Ω[S⁄R]} (hz : ∀ j, logOp B b j z = 0) : extDeriv R S z = 0 := by
  rw [← B.ExteriorAlgebra.linearCombination_repr z, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  obtain ⟨h, hs, hh⟩ := exists_repr_eq_of_logOp_eq_zero p hB hz s
  rw [hs, mul_comm, mul_smul, extDeriv_smul_of_D_eq_zero hh, extDeriv_prod_pow_smul_basis hB,
    smul_zero]

/-- A form killed by all the `L_j` represents a value of the inverse Cartier operator. -/
private theorem exists_inverseCartier_eq_mk [IsReduced S] (hB : ∀ i, D R S (b i) = B i)
    (hS : ∀ x, D R S x = 0 → ∃ y, y ^ p = x)
    {z : ExteriorAlgebra S Ω[S⁄R]} (hz : ∀ j, logOp B b j z = 0) :
    ∃ ω, inverseCartier p R S ω = Ideal.Quotient.mk _ ⟨z, (IsDGAlgebra.mem_cycles _).mpr
      (extDeriv_eq_zero_of_logOp_eq_zero p hB hz)⟩ := by
  classical
  have hroot (s : Finset ι) :
      ∃ y, B.ExteriorAlgebra.repr z s = (∏ i ∈ s, b i) ^ (p - 1) * y ^ p := by
    obtain ⟨h, hs, hh⟩ := exists_repr_eq_of_logOp_eq_zero p hB hz s
    obtain ⟨y, rfl⟩ := hS h hh
    exact ⟨y, hs⟩
  choose y hy using hroot
  let c : Finset ι →₀ S := Finsupp.onFinset (B.ExteriorAlgebra.repr z).support
    (fun s ↦ if B.ExteriorAlgebra.repr z s = 0 then 0 else y s) (by simp +contextual)
  obtain ⟨θ, hθ, hθ'⟩ :=
    exists_inverseCartier_eq_mk_and_repr_eq p hB (B.ExteriorAlgebra.repr.symm c)
  refine ⟨_, hθ.trans (congrArg _ (Subtype.ext (B.ExteriorAlgebra.ext_elem fun s ↦ ?_)))⟩
  rw [hθ', LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]
  split_ifs with h
  · rw [h, zero_pow hp.out.ne_zero, mul_zero]
  · rw [hy]

end Basis

end CharP

/-- **The Cartier isomorphism in a basis.** Let `S` be a reduced `R`-algebra of characteristic `p`
such that `Ω[S⁄R]` has a basis of exact differentials `db_i`, and such that every element of `S`
with zero differential is a `p`-th power. Then the inverse Cartier operator
`⋀_S Ω[S⁄R] → H(⋀_S Ω[S⁄R])` is bijective. An example is `S = 𝔽_p[t]` over `R = 𝔽_p`. -/
theorem bijective_inverseCartier_of_basis (p : ℕ) [hp : Fact p.Prime] [CharP S p]
    [IsReduced S] (hB : ∀ i, D R S (b i) = B i) (hS : ∀ x, D R S x = 0 → ∃ y, y ^ p = x) :
    Function.Bijective (inverseCartier p R S) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun ω hω ↦ ?_
    obtain ⟨θ, hθ, hθ'⟩ := exists_inverseCartier_eq_mk_and_repr_eq p hB ω
    have hker : ∀ j, logOp B b j θ = 0 :=
      logOp_eq_zero_of_repr_eq p hB fun s ↦ ⟨_, hθ' s, by
        rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul S, CharP.cast_eq_zero, zero_smul]⟩
    -- `θ = dη` with `η` killed by all the `L_j`, and such an `η` is closed.
    obtain ⟨η, hη⟩ := (IsDGAlgebra.mem_boundaries _).mp
      ((IsDGAlgebra.quotientMk_eq_zero_iff _).mp (hθ.symm.trans hω))
    obtain ⟨Q, hQd, hQ, -, hQη⟩ := exists_projection p hB η
    have hθ0 : (θ : ExteriorAlgebra S Ω[S⁄R]) = 0 := by
      rw [← hQ _ hker, ← hη, ← hQd, extDeriv_eq_zero_of_logOp_eq_zero p hB hQη]
    refine B.ExteriorAlgebra.ext_elem fun s ↦ ?_
    have hs := hθ' s
    rw [hθ0, map_zero, zero_apply, eq_comm] at hs
    have hreg : IsLeftRegular ((∏ i ∈ s, b i) ^ (p - 1)) :=
      (IsLeftRegular.prod fun i _ ↦ isLeftRegular_of_D_eq_basis hB i).pow _
    simpa using eq_zero_of_pow_eq_zero (hreg.mul_left_eq_zero_iff.mp hs)
  · intro c
    obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨Q, -, -, hQ, hQz⟩ := exists_projection p hB z
    obtain ⟨ω, hω⟩ := exists_inverseCartier_eq_mk p hB hS hQz
    exact ⟨ω, hω.trans ((IsDGAlgebra.quotientMk_eq_quotientMk_iff _).mpr
      (hQ z ((IsDGAlgebra.mem_cycles _).mp hz))).symm⟩

end TauCeti.KaehlerDeRham
