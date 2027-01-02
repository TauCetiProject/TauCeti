/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Frobenius.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Form
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Data.Multiset.Sort
import TauCeti.Data.Nat.ModEq
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.PMonomialOperator
import TauCeti.RingTheory.Kaehler.DeRham.Coordinates
import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
import TauCeti.RingTheory.Kaehler.DualDerivation
import TauCeti.RingTheory.Kaehler.Frobenius.Generation

/-!
# The Cartier isomorphism in coordinates

Let `A` be an `R`-algebra of prime characteristic `p`, with Frobenius image `A' = R[A ^ p]`. Assume
that `Ω[A⁄R]` has a basis of exact differentials `ds_i`, possibly infinite, and that the `s_i`
generate `A` over `A'`. The second condition holds when `A` is essentially of finite type over `A'`
(`TauCeti.adjoin_frobeniusImage_eq_top`), so both hold for étale coordinates on a smooth algebra or
on a local ring of a smooth algebra.

This file proves the **Cartier isomorphism** for `A`: the de Rham cohomology of `A` over `R` is
free over `A'` on the classes of `θ_S = (∏ i ∈ S, s i ^ (p - 1)) ds_S`, for `S` a finite set
of coordinates. The class of `θ_S` is the image of `ds_S` under the inverse Cartier operator `C⁻¹`.
If `A` is reduced and `A'` consists of `p`-th powers, for instance if `R` is perfect, then
`C⁻¹ : Ω• → H(Ω•)` is bijective.

The special case of a polynomial algebra, with a basis over `R` instead of `A'`, is in
`TauCeti.RingTheory.Kaehler.DeRham.Cartier.Isomorphism`.

## Main definitions

* `TauCeti.KaehlerDeRham.cartierEquiv`: the Cartier isomorphism, `β ↦ [∑ S, β S • θ_S]` for
  coefficients `β S ∈ A'`.

## Main results

* `TauCeti.KaehlerDeRham.smul_basis_mem_range_of_not_dvd`: a closed form `c s^a ds_S` is exact if
  some weight `a i + [i ∈ S]` is not divisible by `p`.
* `TauCeti.KaehlerDeRham.cartierEquiv_smul`, `TauCeti.KaehlerDeRham.cartierEquiv_single`,
  `TauCeti.KaehlerDeRham.cartierEquiv_single_mem_cohomologyGrading`: `A'`-linearity, basis values,
  and cohomological degrees of `cartierEquiv`.
* `TauCeti.KaehlerDeRham.cartierEquiv_mem_cohomologyGrading_iff`: support in a given degree.
* `TauCeti.KaehlerDeRham.inverseCartier_eq_cartierEquiv`: in coordinates, `C⁻¹` raises the
  coefficients to the `p`-th power.
* `TauCeti.KaehlerDeRham.bijective_inverseCartier` and
  `TauCeti.KaehlerDeRham.bijective_inverseCartier_of_essFiniteType`: `C⁻¹` is bijective.

## Implementation notes

Every form is a sum of forms `c s^a ds_S` with `c ∈ A'`. The Lie derivative `Lᵢ` along `s i ∂ᵢ`
multiplies such a form by its weight `a i + [i ∈ S]`, so `1 - Lᵢ ^ (p - 1)` projects onto the forms
of weight divisible by `p`. By the Cartan formula this projection is homotopic to the identity on
closed forms. For a given form `z`, the product `P` over the finitely many coordinates `i` occurring
in `z` sends `z` to a combination of the `θ_S`, which are closed, and it fixes all such
combinations. So every closed form is cohomologous to such a combination. If a combination is
exact, say `dη`, then, with `P` chosen for `η`, it equals `P (dη) = d (P η) = 0`. The monomials
`s^a` need not be independent over `A'` for this argument.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 7.2.
* B. Bhatt, *p-adic derived de Rham cohomology*, arXiv:1204.6560, Theorem 3.2.
-/

public section

open KaehlerDifferential CliffordAlgebra Finset

namespace TauCeti.KaehlerDeRham

/-- If `p = 0` in `A`, every element of the Frobenius image `R[A ^ p]`, viewed as a `0`-form, is
closed. -/
theorem algebraMap_mem_cycles_of_mem_frobeniusImage {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {p : ℕ} (hp : (p : A) = 0) (c : frobeniusImage R A p) :
    algebraMap A (ExteriorAlgebra A Ω[A⁄R]) c ∈ (isDGAlgebra R A).cycles := by
  rw [IsDGAlgebra.mem_cycles, extDeriv_algebraMap,
    apply_eq_zero_of_mem_frobeniusImage p hp _ c.property, map_zero]

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [LinearOrder ι]
  {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A} (hb : ∀ i, D R A (s i) = b i)
  {p : ℕ} [Fact p.Prime] [CharP A p]

/-! ### Euler derivations and weights -/

variable (b s) in
/-- The Lie derivative along the Euler derivation `s i • ∂ᵢ`. -/
private noncomputable abbrev eulerLie (i : ι) : Module.End R (ExteriorAlgebra A Ω[A⁄R]) :=
  (s i • b.dualDerivation i).deRhamLieDeriv (s i • b.dualDerivation i).D_apply_algebraMap_eq_zero

include hb in
/-- `eulerLie b s i` acts on the wedge basis element `b.ExteriorAlgebra S` by `1` if `i ∈ S` and
`0` otherwise. -/
private theorem eulerLie_basis (i : ι) (S : Finset ι) :
    eulerLie b s i (b.ExteriorAlgebra S) = (if i ∈ S then 1 else 0 : A) • b.ExteriorAlgebra S := by
  have hE (j : ι) : (s i • b.dualDerivation i) (s j) = (Pi.single i 1 : ι → R) j • s j := by
    rw [smul_apply, b.dualDerivation_apply_of_kaehlerD_eq hb, Pi.single_apply]
    split_ifs with h <;> simp [h]
  have hsum : (S.sort.map (Pi.single i 1 : ι → R)).sum = if i ∈ S then 1 else 0 := by
    rw [← Finset.sort_val, Multiset.sum_map_sort, ← Finset.sum_eq_multiset_sum,
      Finset.sum_pi_single']
  rw [b.exteriorAlgebra_eq_prod_map_sort, List.map_map, Function.comp_def]
  simp_rw [← hb]
  rw [Derivation.deRhamLieDeriv_prod_ι_D hE, hsum]
  split <;> simp

variable (b s) in
/-- The form `c s^a ds_S` with `c` in the Frobenius image. -/
private noncomputable def monomialForm (c : frobeniusImage R A p) (a : ι →₀ ℕ) (S : Finset ι) :
    ExteriorAlgebra A Ω[A⁄R] :=
  ((c : A) * a.prod fun j n ↦ s j ^ n) • b.ExteriorAlgebra S

/-- The weight of `s^a ds_S` in the coordinate `i`. -/
private def weight (a : ι →₀ ℕ) (S : Finset ι) (i : ι) : ℕ :=
  a i + if i ∈ S then 1 else 0

omit [Fact p.Prime] [CharP A p] in
include hb in
private theorem eulerLie_monomialForm (hp : (p : A) = 0) (i : ι) (c : frobeniusImage R A p)
    (a : ι →₀ ℕ) (S : Finset ι) : eulerLie b s i (monomialForm b s c a S) =
      weight a S i • monomialForm b s c a S := by
  have hc : (s i • b.dualDerivation i) (c : A) = 0 :=
    apply_eq_zero_of_mem_frobeniusImage p hp _ c.property
  rw [monomialForm, Derivation.deRhamLieDeriv_smul,
    eulerLie_basis hb, Derivation.leibniz, hc,
    Derivation.smul_apply_prod_pow_of_apply_eq _ (b.dualDerivation_apply_of_kaehlerD_eq hb i),
    ← Nat.cast_smul_eq_nsmul A]
  simp only [smul_eq_mul, mul_zero, add_zero, smul_smul, ← add_smul]
  congr 1
  split_ifs with hi <;> simp [weight, hi] <;> ring

omit [Fact p.Prime] [CharP A p] in
include hb in
private theorem eulerLie_pow_monomialForm (hp : (p : A) = 0) (i : ι) (n : ℕ)
    (c : frobeniusImage R A p) (a : ι →₀ ℕ) (S : Finset ι) :
    (eulerLie b s i ^ n) (monomialForm b s c a S) =
      weight a S i ^ n • monomialForm b s c a S := by
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
  exact Module.End.pow_apply_of_eq_smul
    ((eulerLie_monomialForm hb hp i c a S).trans (Nat.cast_smul_eq_nsmul R _ _).symm) n

include hb in
/-- **Exactness of closed monomial forms.** A closed form `c s^a ds_S`, with `c` in the Frobenius
image, is exact if its weight `a i + [i ∈ S]` in some coordinate `i` is not divisible by `p`. -/
theorem smul_basis_mem_range_of_not_dvd (c : frobeniusImage R A p) (a : ι →₀ ℕ) (S : Finset ι)
    (hz : extDeriv R A (((c : A) * a.prod fun j n ↦ s j ^ n) • b.ExteriorAlgebra S) = 0) {i : ι}
    (hi : ¬ p ∣ a i + if i ∈ S then 1 else 0) :
    ((c : A) * a.prod fun j n ↦ s j ^ n) • b.ExteriorAlgebra S ∈
      LinearMap.range (extDeriv R A) := by
  have h := (s i • b.dualDerivation i).deRhamLieDeriv_pow_mem_range
    (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt) hz
  rwa [← monomialForm, eulerLie_pow_monomialForm hb (CharP.cast_eq_zero A p),
    ← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, natCast_pow_sub_one_eq_ite, weight,
    ite_eq_right hi, one_smul] at h

include hb in
/-- An operator commuting with `d`, homotopic to the identity on closed forms, which projects onto
the forms of weight divisible by `p` in the coordinates of `T`. It is a product of operators
`1 - L ^ (p - 1)`, for `L` the Lie derivative along `s i ∂ᵢ`. -/
private theorem exists_weightProjection (T : Finset ι) :
    ∃ P : Module.End R (ExteriorAlgebra A Ω[A⁄R]),
      (∀ z, extDeriv R A (P z) = P (extDeriv R A z)) ∧
      (∀ z, extDeriv R A z = 0 → z - P z ∈ LinearMap.range (extDeriv R A)) ∧
      ∀ (c : frobeniusImage R A p) (a : ι →₀ ℕ) (S : Finset ι), P (monomialForm b s c a S) =
        if ∀ i ∈ T, p ∣ weight a S i then monomialForm b s c a S else 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, by simp⟩
  | insert k T _ ih =>
    obtain ⟨P, hd, hP, hm⟩ := ih
    refine ⟨(1 - eulerLie b s k ^ (p - 1)) * P, fun z ↦ ?_, fun z hz ↦ ?_, fun c a S ↦ ?_⟩
    · have hc := Function.Commute.iterate_right ((s k • b.dualDerivation k).extDeriv_deRhamLieDeriv
        (s k • b.dualDerivation k).D_apply_algebraMap_eq_zero) (p - 1)
      simp [pow_apply_eq_iterate, hc (P z), hd]
    · have hz' : extDeriv R A (P z) = 0 := by rw [hd, hz, map_zero]
      have h := (s k • b.dualDerivation k).deRhamLieDeriv_pow_mem_range
        (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt) hz'
      convert add_mem (hP z hz) h using 1
      simp [sub_add]
    · have h : (eulerLie b s k ^ (p - 1)) (monomialForm b s c a S) =
          if p ∣ weight a S k then 0 else monomialForm b s c a S := by
        rw [eulerLie_pow_monomialForm hb (CharP.cast_eq_zero A p), ← Nat.cast_smul_eq_nsmul A,
          Nat.cast_pow, natCast_pow_sub_one_eq_ite]
        split_ifs <;> simp
      rw [mul_apply_eq_comp, hm]
      simp only [forall_mem_insert]
      by_cases h₁ : ∀ i ∈ T, p ∣ weight a S i
      · rw [ite_eq_left h₁, LinearMap.sub_apply, h]
        by_cases h₂ : p ∣ weight a S k
        · rw [ite_eq_left h₂, sub_zero, ite_eq_left ⟨h₂, h₁⟩, one_apply_eq_self]
        · rw [ite_eq_right h₂, one_apply_eq_self, sub_self, ite_eq_right fun h ↦ h₂ h.1]
      · rw [ite_eq_right h₁, map_zero, ite_eq_right fun h ↦ h₁ h.2]

/-! ### The forms of weight divisible by `p` -/

variable (b s p) in
/-- The combination `∑ S, β S • cartierForm S`, as a linear map in the finitely supported
coefficients `β S` in the Frobenius image. -/
noncomputable def cartierSum :
    (Finset ι →₀ frobeniusImage R A p) →ₗ[frobeniusImage R A p] ExteriorAlgebra A Ω[A⁄R] :=
  Finsupp.linearCombination (frobeniusImage R A p) (cartierForm b s p)

omit [Fact p.Prime] [CharP A p] in
/-- The value of `cartierSum` is the sum defining it. -/
theorem cartierSum_apply (β : Finset ι →₀ frobeniusImage R A p) :
    cartierSum b s p β = β.sum fun S c ↦ (c : A) • cartierForm b s p S :=
  Finsupp.linearCombination_apply (frobeniusImage R A p) β

omit [Fact p.Prime] [CharP A p] in
/-- `cartierSum` takes the family with single value `c` at `S` to `c • cartierForm S`. -/
@[simp]
theorem cartierSum_single (S : Finset ι) (c : frobeniusImage R A p) :
    cartierSum b s p (Finsupp.single S c) = (c : A) • cartierForm b s p S := by
  rw [cartierSum, Finsupp.linearCombination_single, Subalgebra.smul_def]

omit [Fact p.Prime] [CharP A p] in
/-- The coordinate of `cartierSum b s p β` at `S` is `β S * ∏ i ∈ S, s i ^ (p - 1)`. -/
theorem repr_cartierSum (β : Finset ι →₀ frobeniusImage R A p) (S : Finset ι) :
    b.ExteriorAlgebra.repr (cartierSum b s p β) S = β S * ∏ i ∈ S, s i ^ (p - 1) := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add β γ hβ hγ => simp [hβ, hγ, add_mul]
  | single T c =>
    rw [cartierSum_single, cartierForm_def, smul_smul, LinearEquiv.map_smul, Module.Basis.repr_self]
    rcases eq_or_ne T S with rfl | h <;> simp [*]

omit [Fact p.Prime] [CharP A p] in
private theorem smul_cartierForm (c : frobeniusImage R A p) (S : Finset ι) :
    (c : A) • cartierForm b s p S =
      monomialForm b s c (Finsupp.indicator S fun _ _ ↦ p - 1) S := by
  rw [monomialForm, cartierForm_def, smul_smul, Finsupp.prod_indicator_index _ fun _ _ ↦ pow_zero _]

omit [Fact p.Prime] [CharP A p] in
private theorem exists_monomialForm_eq {a : ι →₀ ℕ} {S : Finset ι} (h : ∀ i, p ∣ weight a S i)
    (c : frobeniusImage R A p) :
    ∃ c' : frobeniusImage R A p, monomialForm b s c a S = (c' : A) • cartierForm b s p S := by
  let a' : ι →₀ ℕ := a.mapRange (· / p) (Nat.zero_div p)
  have ha : a = p • a' + Finsupp.indicator S fun _ _ ↦ p - 1 := Finsupp.ext fun i ↦ by
    have := Nat.div_mul_add_ite_sub_one_of_dvd (by simpa only [weight] using h i)
    simpa [a', Finsupp.indicator_apply, mul_comm p] using this.symm
  have hprod : (a.prod fun j n ↦ s j ^ n) =
      (a'.prod fun j n ↦ s j ^ n) ^ p * ∏ i ∈ S, s i ^ (p - 1) := by
    conv_lhs => rw [ha]
    rw [Finsupp.prod_add_index' (by simp) fun _ _ _ ↦ pow_add ..,
      Finsupp.prod_indicator_index _ fun _ _ ↦ pow_zero _,
      Finsupp.prod_of_support_subset _ Finsupp.support_smul _ fun _ _ ↦ pow_zero _, Finsupp.prod,
      ← prod_pow]
    simp [pow_mul']
  refine ⟨c * ⟨_, pow_mem_frobeniusImage R A p (a'.prod fun j n ↦ s j ^ n)⟩, ?_⟩
  rw [monomialForm, cartierForm_def, smul_smul, hprod, Subalgebra.coe_mul, mul_assoc]

variable (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤)

omit [Fact p.Prime] [CharP A p] in
include hs in
private theorem mem_closure_monomialForm (z : ExteriorAlgebra A Ω[A⁄R]) :
    z ∈ AddSubgroup.closure {z | ∃ (c : frobeniusImage R A p) (a : ι →₀ ℕ) (S : Finset ι),
      monomialForm b s c a S = z} := by
  rw [← b.ExteriorAlgebra.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_mem fun S _ ↦ ?_
  obtain ⟨q, hq⟩ := (MvPolynomial.aeval_surjective_iff_adjoin_range_eq_top.mpr hs)
    (b.ExteriorAlgebra.repr z S)
  rw [← hq, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, sum_smul]
  exact sum_mem fun v _ ↦ AddSubgroup.subset_closure ⟨_, v, S, rfl⟩

include hb hs in
/-- For every form `z`, an operator commuting with `d`, homotopic to the identity on closed forms,
which fixes the combinations of the forms `cartierForm S` and sends `z` to such a combination. It is
the projection of `exists_weightProjection` for the coordinates occurring in `z`. -/
private theorem exists_cartierProjection (z : ExteriorAlgebra A Ω[A⁄R]) :
    ∃ P : Module.End R (ExteriorAlgebra A Ω[A⁄R]),
      (∀ z, extDeriv R A (P z) = P (extDeriv R A z)) ∧
      (∀ z, extDeriv R A z = 0 → z - P z ∈ LinearMap.range (extDeriv R A)) ∧
      (∃ β, cartierSum b s p β = P z) ∧
      ∀ β, P (cartierSum b s p β) = cartierSum b s p β := by
  choose P hd hP hm using exists_weightProjection (p := p) hb
  have key : ∃ T, ∀ T', T ⊆ T' → P T' z ∈ LinearMap.range (cartierSum b s p) := by
    induction mem_closure_monomialForm (p := p) (b := b) hs z using
      AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨c, a, S, rfl⟩ := hz
      refine ⟨a.support ∪ S, fun T' hT ↦ ?_⟩
      rw [hm]
      split_ifs with h
      · obtain ⟨c', hc'⟩ := exists_monomialForm_eq (b := b) (s := s) (fun i ↦ by
          by_cases hi : i ∈ T'
          · exact h i hi
          · have hi' : a i = 0 ∧ i ∉ S := by simpa using fun h ↦ hi (hT h)
            simp [weight, hi'.1, hi'.2]) c
        exact ⟨Finsupp.single S c', by rw [cartierSum_single, hc']⟩
      · exact zero_mem _
    | zero => exact ⟨∅, fun _ _ ↦ by rw [map_zero]; exact zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨⟨T₁, h₁⟩, ⟨T₂, h₂⟩⟩ := And.intro hy hz
      refine ⟨T₁ ∪ T₂, fun T' hT ↦ ?_⟩
      rw [map_add]
      exact add_mem (h₁ _ (union_subset_left hT)) (h₂ _ (union_subset_right hT))
    | neg y _ hy =>
      obtain ⟨T, h⟩ := hy
      exact ⟨T, fun T' hT ↦ by rw [map_neg]; exact neg_mem (h T' hT)⟩
  obtain ⟨T, hT⟩ := key
  refine ⟨P T, hd T, hP T, hT T subset_rfl, fun β ↦ ?_⟩
  rw [cartierSum_apply, Finsupp.sum, map_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [smul_cartierForm, hm, ite_eq_left fun i _ ↦ ?_]
  have := (Fact.out : p.Prime).one_le
  by_cases hi : i ∈ S <;> simp [weight, hi, Nat.sub_add_cancel this]

omit [Fact p.Prime] [CharP A p] in
include hb in
/-- If `p = 0` in `A`, the combinations `∑ S, β S • cartierForm S` are closed. -/
theorem cartierSum_mem_cycles (hp : (p : A) = 0) (β : Finset ι →₀ frobeniusImage R A p) :
    cartierSum b s p β ∈ (isDGAlgebra R A).cycles := by
  rw [cartierSum_apply]
  refine sum_mem fun S _ ↦ ?_
  simp only [Algebra.smul_def]
  exact mul_mem (algebraMap_mem_cycles_of_mem_frobeniusImage hp (β S)) (cartierForm_mem_cycles hb S)

include hb in
/-- The forms `(∏ i ∈ S, s i ^ (p - 1)) ds_S` are linearly independent over the Frobenius image. -/
theorem cartierSum_injective : Function.Injective (cartierSum (R := R) b s p) := by
  refine (injective_iff_map_eq_zero _).2 fun β hβ ↦ Finsupp.ext fun S ↦ Subtype.ext ?_
  have hS : (β S : A) * ∏ i ∈ S, s i ^ (p - 1) = 0 := by rw [← repr_cartierSum, hβ]; simp
  obtain ⟨φ, hφ, hpow⟩ := exists_pMonomialOperators (p := p)
    (D := fun i : S ↦ b.dualDerivation i) (x := fun i : S ↦ s i)
    fun i j ↦ by simp only [b.dualDerivation_apply_of_kaehlerD_eq hb, Subtype.ext_iff, eq_comm]
  let γ : S →₀ Fin p := Finsupp.equivFunOnFinite.symm fun _ ↦
    ⟨p - 1, Nat.sub_one_lt (NeZero.ne p)⟩
  have hγ : pMonomial p (fun i : S ↦ s i) γ = ∏ i ∈ S, s i ^ (p - 1) := by
    rw [pMonomial_eq_fintype_prod]
    exact (prod_congr rfl fun i _ ↦ by simp [γ]).trans (prod_coe_sort S fun i ↦ s i ^ (p - 1))
  have h := congr(φ γ $hS)
  rwa [map_mul_of_mem_frobeniusImage (φ γ) (by simpa only [smul_eq_mul] using hpow γ)
    (β S).property, ← hγ, hφ, ite_eq_left rfl, smul_eq_mul, mul_one, map_zero] at h

include hb hs in
/-- Every closed form is cohomologous to a combination of the forms `cartierForm S`. -/
theorem exists_sub_cartierSum_mem_range {z : ExteriorAlgebra A Ω[A⁄R]}
    (hz : extDeriv R A z = 0) :
    ∃ β, z - cartierSum b s p β ∈ LinearMap.range (extDeriv R A) := by
  obtain ⟨P, -, hP, ⟨β, h⟩, -⟩ := exists_cartierProjection (p := p) hb hs z
  exact ⟨β, h ▸ hP z hz⟩

include hb hs in
/-- A combination of the forms `cartierForm S` is exact only if its coefficients vanish. -/
theorem eq_zero_of_cartierSum_mem_range {β : Finset ι →₀ frobeniusImage R A p}
    (h : cartierSum b s p β ∈ LinearMap.range (extDeriv R A)) : β = 0 := by
  obtain ⟨η, hη⟩ := h
  obtain ⟨P, hd, -, ⟨γ, hγ⟩, hPβ⟩ := exists_cartierProjection (p := p) hb hs η
  refine cartierSum_injective hb ?_
  rw [map_zero, ← hPβ, ← hη, ← hd, ← hγ]
  exact (IsDGAlgebra.mem_cycles _).1 (cartierSum_mem_cycles hb (CharP.cast_eq_zero A p) γ)

/-! ### The Cartier isomorphism -/

/-- **The Cartier isomorphism in coordinates.** The classes of the forms
`(∏ i ∈ S, s i ^ (p - 1)) ds_S`, for `S` a finite set of coordinates, freely generate the de Rham
cohomology of `A` over the Frobenius image `R[A ^ p]`. -/
noncomputable def cartierEquiv (hb : ∀ i, D R A (s i) = b i)
    (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤) :
    (Finset ι →₀ frobeniusImage R A p) ≃ₗ[R] (isDGAlgebra R A).Cohomology :=
  .ofBijective ((Ideal.Quotient.mkₐ R (isDGAlgebra R A).boundaries.asIdeal).toLinearMap ∘ₗ
    ((cartierSum b s p).restrictScalars R).codRestrict (isDGAlgebra R A).cycles.toSubmodule
      (cartierSum_mem_cycles hb (CharP.cast_eq_zero A p))) <| by
  refine ⟨(injective_iff_map_eq_zero _).2 fun β hβ ↦ ?_, fun x ↦ ?_⟩
  · exact eq_zero_of_cartierSum_mem_range hb hs
      ((IsDGAlgebra.mem_boundaries _).1 ((IsDGAlgebra.quotientMk_eq_zero_iff _).1 hβ))
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨β, hβ⟩ := exists_sub_cartierSum_mem_range (p := p) hb hs
      ((IsDGAlgebra.mem_cycles _).1 z.property)
    exact ⟨β, ((IsDGAlgebra.quotientMk_eq_quotientMk_iff _).2 hβ).symm⟩

/-- The Cartier isomorphism sends `β` to the class of `∑ S, β S • cartierForm S`. -/
theorem cartierEquiv_apply (β : Finset ι →₀ frobeniusImage R A p) :
    cartierEquiv hb hs β =
      Ideal.Quotient.mk _
        ⟨cartierSum b s p β, cartierSum_mem_cycles hb (CharP.cast_eq_zero A p) β⟩ := (rfl)

/-- The Cartier isomorphism is linear over the Frobenius image `R[A ^ p]`. -/
theorem cartierEquiv_smul (c : frobeniusImage R A p) (β : Finset ι →₀ frobeniusImage R A p) :
    cartierEquiv hb hs (c • β) =
      Ideal.Quotient.mk _
        ⟨algebraMap A (ExteriorAlgebra A Ω[A⁄R]) c,
          algebraMap_mem_cycles_of_mem_frobeniusImage (CharP.cast_eq_zero A p) c⟩ *
        cartierEquiv hb hs β := by
  rw [cartierEquiv_apply, cartierEquiv_apply, ← map_mul]
  congr 1
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, ← Algebra.smul_def, ← Subalgebra.smul_def]
  exact (cartierSum b s p).map_smul c β

/-- The Cartier isomorphism sends the single-coordinate family `Finsupp.single S c` to the class of
`c • cartierForm b s p S`. -/
@[simp]
theorem cartierEquiv_single (S : Finset ι) (c : frobeniusImage R A p) :
    cartierEquiv hb hs (Finsupp.single S c) =
      Ideal.Quotient.mk _
        ⟨(c : A) • cartierForm b s p S,
          by
            rw [← cartierSum_single]
            exact cartierSum_mem_cycles hb (CharP.cast_eq_zero A p) _⟩ := by
  rw [cartierEquiv_apply]
  congr 1
  exact Subtype.ext (cartierSum_single S c)

/-- The Cartier basis class `cartierEquiv hb hs (Finsupp.single S c)` has cohomological degree
`#S`. -/
theorem cartierEquiv_single_mem_cohomologyGrading (S : Finset ι) (c : frobeniusImage R A p) :
    cartierEquiv hb hs (Finsupp.single S c) ∈ (isDGAlgebra R A).cohomologyGrading #S := by
  rw [cartierEquiv_single, (isDGAlgebra R A).mem_cohomologyGrading]
  refine ⟨_, ?_, rfl⟩
  exact ExteriorAlgebra.mem_restrictScalarsIntegerGrading_natCast.mpr
    (Submodule.smul_mem _ _ (cartierForm_mem_exteriorPower b s p S))

/-- A Cartier class has degree `q` exactly when its coordinates vanish outside degree `q`. -/
theorem cartierEquiv_mem_cohomologyGrading_iff (β : Finset ι →₀ frobeniusImage R A p) (q : ℤ) :
    cartierEquiv hb hs β ∈ (isDGAlgebra R A).cohomologyGrading q ↔
      ∀ S : Finset ι, (#S : ℤ) ≠ q → β S = 0 := by
  let G := (isDGAlgebra R A).cohomologyGrading
  have hproj : (DirectSum.decompose G (cartierEquiv hb hs β) q : (isDGAlgebra R A).Cohomology) =
      cartierEquiv hb hs (β.filter fun S ↦ (#S : ℤ) = q) := by
    induction β using Finsupp.induction_linear with
    | zero => rw [Finsupp.filter_zero]; simp
    | add β γ hβ hγ => simp [hβ, hγ, DirectSum.decompose_add, Finsupp.filter_add]
    | single S c =>
      have hS := cartierEquiv_single_mem_cohomologyGrading hb hs S c
      by_cases h : (#S : ℤ) = q
      · rw [Finsupp.filter_single_of_pos (fun S ↦ (#S : ℤ) = q) h, ← h,
          DirectSum.decompose_of_mem_same G hS]
      · rw [Finsupp.filter_single_of_neg (fun S ↦ (#S : ℤ) = q) h,
          DirectSum.decompose_of_mem_ne G hS h, map_zero]
  constructor
  · intro h S hS
    rw [DirectSum.decompose_of_mem_same G h] at hproj
    rw [(cartierEquiv hb hs).injective hproj, Finsupp.filter_apply_neg (fun S ↦ (#S : ℤ) = q) _ hS]
  · intro h
    rw [Finsupp.filter_eq_self_iff _ _ |>.2 fun S hS ↦ by_contra fun hne ↦ hS (h S hne)] at hproj
    exact hproj ▸ (DirectSum.decompose G (cartierEquiv hb hs β) q).property

/-- In coordinates, the inverse Cartier operator raises the coefficients to the `p`-th power. -/
theorem inverseCartier_eq_cartierEquiv (x : ExteriorAlgebra A Ω[A⁄R]) :
    inverseCartier p R A x = cartierEquiv hb hs ((b.ExteriorAlgebra.repr x).mapRange
      (fun a ↦ ⟨a ^ p, pow_mem_frobeniusImage R A p a⟩)
      (Subtype.ext (zero_pow (Fact.out : p.Prime).ne_zero))) := by
  obtain ⟨θ, h, hθ⟩ := exists_inverseCartier_eq_mk_and_repr_eq p hb x
  rw [h, cartierEquiv_apply]
  congr 1
  refine Subtype.ext (b.ExteriorAlgebra.ext_elem fun S ↦ ?_)
  simp [hθ, repr_cartierSum, Finset.prod_pow, mul_comm]

omit [LinearOrder ι] in
include hb hs in
/-- **The Cartier isomorphism.** Let `A` be a reduced `R`-algebra of prime characteristic `p` such
that every element of `R` is a `p`-th power in `A`, for instance over a perfect ring `R`. If
`Ω[A⁄R]` has a basis of exact differentials `ds_i` and the `s_i` generate `A` over its
Frobenius image, then the inverse Cartier operator is bijective. -/
theorem bijective_inverseCartier [IsReduced A] (hR : ∀ r : R, ∃ a : A, a ^ p = algebraMap R A r) :
    Function.Bijective (inverseCartier p R A) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  refine ⟨fun x y h ↦ b.ExteriorAlgebra.ext_elem fun S ↦ ?_, fun y ↦ ?_⟩
  · rw [inverseCartier_eq_cartierEquiv hb hs, inverseCartier_eq_cartierEquiv hb hs,
      EmbeddingLike.apply_eq_iff_eq] at h
    exact frobenius_inj A p (by
      simpa [frobenius_def] using congrArg Subtype.val (DFunLike.congr_fun h S))
  · obtain ⟨β, rfl⟩ := (cartierEquiv hb hs).surjective y
    choose g hg using fun c : frobeniusImage R A p ↦
      exists_pow_eq_of_mem_frobeniusImage hR c.property
    have hg0 : g 0 = 0 := eq_zero_of_pow_eq_zero (hg 0)
    refine ⟨b.ExteriorAlgebra.repr.symm (β.mapRange g hg0), ?_⟩
    rw [inverseCartier_eq_cartierEquiv hb hs]
    congr 1
    ext S
    simp [hg]

omit [LinearOrder ι] in
include hb in
/-- **The Cartier isomorphism for algebras essentially of finite type over the Frobenius image.**
Let `A` be a reduced `R`-algebra of prime characteristic `p` that is essentially of finite type over
`frobeniusImage R A p` and such that every element of `R` is a `p`-th power in `A`. If `Ω[A⁄R]` has
a basis of exact differentials, as for étale coordinates on a smooth algebra or its local rings,
then the inverse Cartier operator is bijective. -/
theorem bijective_inverseCartier_of_essFiniteType [IsReduced A]
    [Algebra.EssFiniteType (frobeniusImage R A p) A]
    (hR : ∀ r : R, ∃ a : A, a ^ p = algebraMap R A r) :
    Function.Bijective (inverseCartier p R A) :=
  bijective_inverseCartier hb (adjoin_frobeniusImage_eq_top p <| by
    rw [← Set.range_comp, Function.comp_def]
    simpa only [hb] using b.span_eq) hR

end TauCeti.KaehlerDeRham
