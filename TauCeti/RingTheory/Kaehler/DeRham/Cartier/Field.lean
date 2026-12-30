/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
import TauCeti.Data.Multiset.Sort
import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
import TauCeti.RingTheory.Derivation.PPow
import TauCeti.RingTheory.Kaehler.DeRham.Coordinates
import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
import TauCeti.RingTheory.Kaehler.PBasis

/-!
# The Cartier isomorphism for fields

Let `k` be a field of characteristic `p`, over a base ring `R` whose image in `k` consists of `p`-th
powers, for instance `ℤ` or a perfect field. This file proves that the inverse Cartier operator

`C⁻¹ : ⋀_k Ω[k⁄R] → H(⋀_k Ω[k⁄R])`, `a ↦ [a ^ p]`, `db ↦ [b ^ (p - 1) db]`

is bijective. The degree `[k : k ^ p]` may be infinite. The condition on the base ring is necessary:
in degree zero, the theorem says that every element of `k` with zero differential is a `p`-th power.

## Main results

* `TauCeti.KaehlerDeRham.bijective_inverseCartier_of_mem_fieldRange`: the Cartier isomorphism for a
  field.

## Implementation notes

Let `db_i` be a basis of `Ω[k⁄R]` of exact differentials, with dual derivations `∂_i`. The
logarithmic derivations `θ_j = b_j ∂_j` commute and satisfy `θ_j ^ p = θ_j`. So their Lie
derivatives `L_j` commute, satisfy `L_j ^ p = L_j`, and commute with `d`. In the basis
`e_s = (∏_{i ∈ s} b_i) ^ (p - 1) db_s` of the de Rham complex, `L_j` applies `θ_j` to each
coefficient. By the Cartan formula, `1 - L_j ^ (p - 1)` changes a closed form by an exact one, and
its image is killed by `L_j`. All but finitely many `L_j` kill a given form. So every closed form is
cohomologous to a form killed by all the `L_j`, that is, to a form whose coefficients in the basis
`e_s` are `p`-th powers. These are the forms that represent the values of `C⁻¹`. The same operators
show that such a form is exact only if it is zero.

The argument uses only that the `b_i` are units, that `k` is reduced, and that every element with
zero differential is a `p`-th power. In the polynomial case
(`TauCeti.KaehlerDeRham.mvPolynomialCohomologyBasis`) the same operators are diagonal in a basis
over the base ring.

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
  obtain ⟨n, hn⟩ : ∃ n, p - 1 = n + 1 := ⟨p - 2, by have := hp.out.two_le; omega⟩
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
    have hd (m : ℕ) (y : ExteriorAlgebra S Ω[S⁄R]) :
        extDeriv R S ((logOp B b k ^ m) y) = (logOp B b k ^ m) (extDeriv R S y) := by
      have h : Commute (extDeriv R S) (logOp B b k) :=
        LinearMap.ext fun x ↦ Derivation.extDeriv_deRhamLieDeriv _ _ x
      exact LinearMap.congr_fun (h.pow_right m).eq y
    refine ⟨Q * (1 - logOp B b k ^ (p - 1)), fun y ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_,
      fun j ↦ ?_, fun j hj ↦ ?_⟩
    · simp [h₁, hd]
    · simp [hn, pow_succ, hy k, h₂ y hy]
    · -- By the Cartan formula `L_k y` is exact, hence so is `L_k ^ (p - 1) y`.
      have hex : (logOp B b k ^ (p - 1)) y ∈ LinearMap.range (extDeriv R S) := by
        refine ⟨(logOp B b k ^ n) (contractLeft
          (b k • B.dualDerivation k).liftKaehlerDifferential y), ?_⟩
        rw [hd, hn, pow_succ, mul_apply_eq_comp, logOp,
          Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_add, hy, map_zero, add_zero]
      have hy' : extDeriv R S ((1 - logOp B b k ^ (p - 1)) y) = 0 := by simp [hd, hy]
      have := add_mem (h₃ _ hy') hex
      rwa [LinearMap.sub_apply, one_apply_eq_self, sub_right_comm, sub_add_cancel] at this
    · exact (h₄ j).mul_right
        ((Commute.one_right _).sub_right ((commute_logOp hB j k).pow_right _))
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · have : logOp B b j * (1 - logOp B b j ^ (p - 1)) = 0 := by
          rw [mul_sub, mul_one, mul_pow_sub_one hp.out.ne_zero, logOp_pow p hB, sub_self]
        rw [← mul_assoc, (h₄ j).eq, mul_assoc, this, mul_zero]
      · rw [← mul_assoc, h₅ j hj, zero_mul]

/-! ### The basis `(∏_{i ∈ s} b_i) ^ (p - 1) db_s` -/

section Basis

variable [LinearOrder ι]

omit hp [CharP S p] in
private theorem pow_smul_basis_eq (hB : ∀ i, D R S (b i) = B i) (s : Finset ι) :
    (∏ i ∈ s, b i) ^ (p - 1) • B.ExteriorAlgebra s =
      (s.sort.map b).prod ^ (p - 1) •
        ((s.sort.map b).map fun x ↦ ExteriorAlgebra.ι S (D R S x)).prod := by
  congr 1
  · rw [← Finset.sort_val, Multiset.prod_map_sort, Finset.prod_eq_multiset_prod]
  · simp [B.exteriorAlgebra_eq_prod_map_sort, Function.comp_def, hB]

omit hp [CharP S p] in
private theorem extDeriv_pow_smul_basis (hB : ∀ i, D R S (b i) = B i) (s : Finset ι) :
    extDeriv R S ((∏ i ∈ s, b i) ^ (p - 1) • B.ExteriorAlgebra s) = 0 := by
  rw [pow_smul_basis_eq p hB, ← IsDGAlgebra.mem_cycles (isDGAlgebra R S)]
  exact prod_pow_smul_prod_ι_D_mem_cycles _ _

private theorem logOp_pow_smul_basis (hB : ∀ i, D R S (b i) = B i) (j : ι) (s : Finset ι) :
    logOp B b j ((∏ i ∈ s, b i) ^ (p - 1) • B.ExteriorAlgebra s) = 0 := by
  rw [pow_smul_basis_eq p hB]
  induction s.sort with
  | nil => simp
  | cons i l ih =>
    have hi : logOp B b j (b i ^ (p - 1) • ExteriorAlgebra.ι S (D R S (b i))) = 0 := by
      have h : ((p - 1 : ℕ) : S) + 1 = 0 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hp.out.one_le, CharP.cast_eq_zero]
      rw [Derivation.deRhamLieDeriv_smul, Derivation.deRhamLieDeriv_ι, Derivation.kaehlerLieDeriv_D,
        Derivation.leibniz_pow]
      rcases eq_or_ne i j with rfl | hij
      · have h' : (b i • B.dualDerivation i) (b i) = b i := by simp [hB]
        rw [h', smul_eq_mul, pow_sub_one_mul (Nat.sub_ne_zero_of_lt hp.out.one_lt), nsmul_eq_mul,
          ← add_smul, ← add_one_mul, h, zero_mul, zero_smul]
      · have h' : (b j • B.dualDerivation j) (b i) = 0 := by simp [hB, hij]
        rw [h', map_zero, map_zero, smul_zero, smul_zero, smul_zero, zero_smul, add_zero]
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_pow,
      ← smul_mul_smul_comm, Derivation.deRhamLieDeriv_mul, hi, ih, zero_mul, mul_zero, add_zero]

variable (hB : ∀ i, D R S (b i) = B i) (hb : ∀ i, IsUnit (b i))

variable (B b) in
/-- The basis `(∏_{i ∈ s} b_i) ^ (p - 1) db_s` of the de Rham complex. -/
private noncomputable abbrev powBasis (hb : ∀ i, IsUnit (b i)) :
    Module.Basis (Finset ι) S (ExteriorAlgebra S Ω[S⁄R]) :=
  B.ExteriorAlgebra.isUnitSMul (w := fun s ↦ (∏ i ∈ s, b i) ^ (p - 1))
    fun _ ↦ (IsUnit.prod_iff.mpr fun i _ ↦ hb i).pow _

omit hp [CharP S p] in
private theorem powBasis_apply (s : Finset ι) :
    powBasis B b p hb s = (∏ i ∈ s, b i) ^ (p - 1) • B.ExteriorAlgebra s :=
  Module.Basis.isUnitSMul_apply _ _

omit hp [CharP S p] in
private theorem repr_eq_mul_repr_powBasis (z : ExteriorAlgebra S Ω[S⁄R]) (s : Finset ι) :
    B.ExteriorAlgebra.repr z s = (∏ i ∈ s, b i) ^ (p - 1) * (powBasis B b p hb).repr z s := by
  rw [Module.Basis.repr_isUnitSMul, Units.smul_def, smul_eq_mul, ← mul_assoc, IsUnit.mul_val_inv,
    one_mul]

include hB in
/-- In the basis `(∏_{i ∈ s} b_i) ^ (p - 1) db_s`, the operator `L_j` applies `b_j ∂_j` to each
coefficient. -/
private theorem powBasis_repr_logOp (z : ExteriorAlgebra S Ω[S⁄R]) (j : ι) (s : Finset ι) :
    (powBasis B b p hb).repr (logOp B b j z) s =
      b j * B.dualDerivation j ((powBasis B b p hb).repr z s) := by
  obtain ⟨c, rfl⟩ := (powBasis B b p hb).repr.symm.surjective z
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    simp only [map_add, add_apply, hc, hc', mul_add]
  | single t a =>
    have ht : logOp B b j (powBasis B b p hb t) = 0 := by
      rw [powBasis_apply, logOp_pow_smul_basis p hB]
    rw [Module.Basis.repr_symm_single, Derivation.deRhamLieDeriv_smul, ht, smul_zero, add_zero,
      LinearEquiv.map_smul, LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one, Finsupp.single_apply,
      Finsupp.single_apply, smul_apply, smul_eq_mul]
    split_ifs <;> simp

include hB in
/-- The coefficients, in the basis `(∏_{i ∈ s} b_i) ^ (p - 1) db_s`, of a form killed by all the
`L_j` have zero differential. -/
private theorem D_powBasis_repr_eq_zero {z : ExteriorAlgebra S Ω[S⁄R]}
    (hz : ∀ j, logOp B b j z = 0) (s : Finset ι) : D R S ((powBasis B b p hb).repr z s) = 0 := by
  refine B.ext_elem fun j ↦ ?_
  have h := powBasis_repr_logOp p hB hb z j s
  rw [hz j, map_zero, zero_apply, eq_comm, (hb j).mul_right_eq_zero] at h
  simpa using h

include p hp hB hb in
/-- A form killed by all the `L_j` is closed. -/
private theorem extDeriv_eq_zero_of_logOp_eq_zero {z : ExteriorAlgebra S Ω[S⁄R]}
    (hz : ∀ j, logOp B b j z = 0) : extDeriv R S z = 0 := by
  rw [← (powBasis B b p hb).linearCombination_repr z, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [extDeriv_smul_of_D_eq_zero (D_powBasis_repr_eq_zero p hB hb hz s), powBasis_apply,
    extDeriv_pow_smul_basis p hB, smul_zero]

include hB hb in
/-- A form killed by all the `L_j` represents a value of the inverse Cartier operator. -/
private theorem exists_inverseCartier_eq_mk (hS : ∀ x, D R S x = 0 → ∃ y, y ^ p = x)
    {z : ExteriorAlgebra S Ω[S⁄R]} (hz : ∀ j, logOp B b j z = 0) :
    ∃ ω, inverseCartier p R S ω = Ideal.Quotient.mk _ ⟨z, (IsDGAlgebra.mem_cycles _).mpr
      (extDeriv_eq_zero_of_logOp_eq_zero p hB hb hz)⟩ := by
  classical
  choose y hy using fun s ↦ hS _ (D_powBasis_repr_eq_zero p hB hb hz s)
  let c : Finset ι →₀ S := Finsupp.onFinset ((powBasis B b p hb).repr z).support
    (fun s ↦ if (powBasis B b p hb).repr z s = 0 then 0 else y s) (by simp +contextual)
  obtain ⟨θ, hθ, hθ'⟩ :=
    exists_inverseCartier_eq_mk_and_repr_eq p hB (B.ExteriorAlgebra.repr.symm c)
  refine ⟨_, hθ.trans (congrArg _ (Subtype.ext (B.ExteriorAlgebra.ext_elem fun s ↦ ?_)))⟩
  rw [hθ', LinearEquiv.apply_symm_apply, repr_eq_mul_repr_powBasis p hb z, Finsupp.onFinset_apply]
  split_ifs with h
  · rw [h, zero_pow hp.out.ne_zero]
  · rw [hy]

end Basis

end CharP

/-- The Cartier isomorphism for a reduced ring with a basis of differentials of units, in which
every element with zero differential is a `p`-th power. -/
private theorem bijective_inverseCartier_of_basis (p : ℕ) [hp : Fact p.Prime] [CharP S p]
    [IsReduced S] (hB : ∀ i, D R S (b i) = B i) (hb : ∀ i, IsUnit (b i))
    (hS : ∀ x, D R S x = 0 → ∃ y, y ^ p = x) :
    Function.Bijective (inverseCartier p R S) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun ω hω ↦ ?_
    obtain ⟨θ, hθ, hθ'⟩ := exists_inverseCartier_eq_mk_and_repr_eq p hB ω
    have hrepr (s : Finset ι) :
        (powBasis B b p hb).repr θ s = B.ExteriorAlgebra.repr ω s ^ p := by
      have := hθ' s
      rw [repr_eq_mul_repr_powBasis p hb] at this
      exact ((IsUnit.prod_iff.mpr fun i _ ↦ hb i).pow _).mul_left_cancel this
    have hker (j : ι) : logOp B b j θ = 0 := by
      refine (powBasis B b p hb).ext_elem fun s ↦ ?_
      rw [powBasis_repr_logOp p hB hb, hrepr, Derivation.leibniz_pow, nsmul_eq_mul]
      simp
    -- `θ = dη` with `η` killed by all the `L_j`, and such an `η` is closed.
    obtain ⟨η, hη⟩ := (IsDGAlgebra.mem_boundaries _).mp
      ((IsDGAlgebra.quotientMk_eq_zero_iff _).mp (hθ.symm.trans hω))
    obtain ⟨Q, hQd, hQ, -, hQη⟩ := exists_projection p hB η
    have hθ0 : (θ : ExteriorAlgebra S Ω[S⁄R]) = 0 := by
      rw [← hQ _ hker, ← hη, ← hQd, extDeriv_eq_zero_of_logOp_eq_zero p hB hb hQη]
    refine B.ExteriorAlgebra.ext_elem fun s ↦ ?_
    have := hrepr s
    rw [hθ0, map_zero, zero_apply, eq_comm] at this
    simpa using eq_zero_of_pow_eq_zero this
  · intro c
    obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨Q, -, -, hQ, hQz⟩ := exists_projection p hB z
    obtain ⟨ω, hω⟩ := exists_inverseCartier_eq_mk p hB hb hS hQz
    exact ⟨ω, hω.trans ((IsDGAlgebra.quotientMk_eq_quotientMk_iff _).mpr
      (hQ z ((IsDGAlgebra.mem_cycles _).mp hz))).symm⟩

/-- **The Cartier isomorphism for a field.** Let `k` be a field of characteristic `p`, and let `R`
be a ring mapping to `k` with image in `k ^ p`, for instance `ℤ` or a perfect field. Then the
inverse Cartier operator `⋀_k Ω[k⁄R] → H(⋀_k Ω[k⁄R])` is bijective. -/
theorem bijective_inverseCartier_of_mem_fieldRange (p : ℕ) [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [Algebra R k] (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    Function.Bijective (inverseCartier p R k) := by
  obtain ⟨t, B, b, hB⟩ := KaehlerDifferential.exists_basis_D R k
  refine bijective_inverseCartier_of_basis p hB (fun i ↦ isUnit_iff_ne_zero.mpr fun h ↦ ?_)
    fun x hx ↦ (D_eq_zero_iff_mem_fieldRange_frobenius hR x).mp hx
  exact B.ne_zero i (by rw [← hB, h, map_zero])

end TauCeti.KaehlerDeRham
