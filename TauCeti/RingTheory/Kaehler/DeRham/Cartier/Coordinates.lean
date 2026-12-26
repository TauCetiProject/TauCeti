/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Frobenius.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Euler
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Data.Nat.ModEq
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.PMonomialOperator
import TauCeti.RingTheory.Kaehler.Frobenius.Generation

/-!
# The Cartier isomorphism in coordinates

Let `A` be an `R`-algebra of prime characteristic `p`, with Frobenius image `A' = R[A ^ p]`. Assume
that `Ω[A⁄R]` has a finite basis of exact differentials `ds_i` and that the `s_i` generate `A` over
`A'`. The second condition holds when `A` is of finite type over `A'`
(`TauCeti.adjoin_frobeniusImage_eq_top`), so both hold for étale coordinates on a smooth algebra or
on a local ring of a smooth algebra.

This file proves the **Cartier isomorphism** for `A`: the de Rham cohomology of `A` over `R` is
free over `A'` on the classes of `θ_S = (∏ i ∈ S, s i ^ (p - 1)) ds_S`, for `S` a set of
coordinates. The class of `θ_S` is the image of `ds_S` under the inverse Cartier operator `C⁻¹`.
If `A` is reduced and `A'` consists of `p`-th powers, for instance if `R` is perfect, then
`C⁻¹ : Ω• → H(Ω•)` is bijective.

The case of a polynomial algebra, with a basis over `R` instead of `A'`, is in
`TauCeti.RingTheory.Kaehler.DeRham.Cartier.Isomorphism`.

## Main definitions

* `TauCeti.KaehlerDeRham.cartierEquiv`: the Cartier isomorphism, `β ↦ [∑ S, β S • θ_S]` for
  coefficients `β S ∈ A'`.

## Main results

* `TauCeti.KaehlerDeRham.cartierEquiv_smul`, `TauCeti.KaehlerDeRham.cartierEquiv_single`,
  `TauCeti.KaehlerDeRham.cartierEquiv_single_mem_cohomologyGrading`: `A'`-linearity, basis values,
  and cohomological degrees of `cartierEquiv`.
* `TauCeti.KaehlerDeRham.inverseCartier_eq_cartierEquiv`: in coordinates, `C⁻¹` raises the
  coefficients to the `p`-th power.
* `TauCeti.KaehlerDeRham.bijective_inverseCartier` and
  `TauCeti.KaehlerDeRham.bijective_inverseCartier_of_finiteType`: `C⁻¹` is bijective.

## Implementation notes

Every form is a sum of forms `c s^a ds_S` with `c ∈ A'`. The Lie derivative `Lᵢ` along `s i ∂ᵢ`
multiplies such a form by its weight `a i + [i ∈ S]`, so `1 - Lᵢ ^ (p - 1)` projects onto the forms
of weight divisible by `p`. By the Cartan formula this projection is homotopic to the identity on
closed forms. The product `P` over all `i` has image the combinations of the `θ_S`, which are
closed. So every closed form is cohomologous to such a combination. If a combination is exact, say
`dη`, then it equals `P (dη) = d (P η) = 0`. The monomials `s^a` need not be independent over `A'`
for this argument.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 7.2.
* B. Bhatt, *p-adic derived de Rham cohomology*, arXiv:1204.6560, Theorem 3.2.
-/

public section

open KaehlerDifferential CliffordAlgebra Finset

namespace TauCeti.KaehlerDeRham

section FrobeniusHelpers

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ℕ}

/-- An `R`-linear endomorphism of `A` that commutes with multiplication by `p`-th powers commutes
with multiplication by every element of `frobeniusImage R A p`. -/
private theorem map_mul_of_mem_frobeniusImage (φ : A →ₗ[R] A)
    (hpow : ∀ a f : A, φ (a ^ p * f) = a ^ p * φ f) {c : A} (hc : c ∈ frobeniusImage R A p)
    (f : A) : φ (c * f) = c * φ f := by
  induction hc using frobeniusImage_induction generalizing f with
  | pow a => exact hpow a f
  | algebraMap r => rw [← Algebra.smul_def, LinearMap.map_smul, Algebra.smul_def]
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_mul]
  | mul x y _ _ hx hy => rw [mul_assoc, hx, hy, mul_assoc]

/-- If every element of `R` is a `p`-th power in `A` (of prime characteristic `p`), then every
element of `frobeniusImage R A p` is a `p`-th power in `A`. -/
private theorem exists_pow_eq_of_mem_frobeniusImage [Fact p.Prime] [CharP A p]
    (hR : ∀ r : R, ∃ a : A, a ^ p = algebraMap R A r) (c : frobeniusImage R A p) :
    ∃ a : A, a ^ p = c := by
  obtain ⟨c, hc⟩ := c
  induction hc using frobeniusImage_induction with
  | pow a => exact ⟨a, rfl⟩
  | algebraMap r => exact hR r
  | add x y _ _ hx hy =>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := And.intro hx hy
    exact ⟨a + b, add_pow_char ..⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := And.intro hx hy
    exact ⟨a * b, mul_pow ..⟩

/-- Every element of the Frobenius image `R[A ^ p]`, viewed as a `0`-form, is closed. -/
theorem algebraMap_mem_cycles_of_mem_frobeniusImage [CharP A p] (c : frobeniusImage R A p) :
    algebraMap A (ExteriorAlgebra A Ω[A⁄R]) c ∈ (isDGAlgebra R A).cycles := by
  rw [IsDGAlgebra.mem_cycles, extDeriv_algebraMap,
    apply_eq_zero_of_mem_frobeniusImage p (CharP.cast_eq_zero A p) _ c.property, map_zero]

end FrobeniusHelpers

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [LinearOrder ι]
  {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A} (hb : ∀ i, D R A (s i) = b i)
  [Fintype ι] {p : ℕ} [Fact p.Prime] [CharP A p]

/-! ### Euler derivations and weights -/

variable (b s) in
/-- The form `c s^a ds_S` with `c` in the Frobenius image. -/
private noncomputable def monomialForm (c : frobeniusImage R A p) (a : ι → ℕ) (S : Finset ι) :
    ExteriorAlgebra A Ω[A⁄R] :=
  ((c : A) * ∏ j, s j ^ a j) • b.ExteriorAlgebra S

/-- The weight of `s^a ds_S` in the coordinate `i`. -/
private def weight (a : ι → ℕ) (S : Finset ι) (i : ι) : ℕ :=
  a i + if i ∈ S then 1 else 0

omit [LinearOrder ι] [Fact p.Prime] [CharP A p] in
include hb in
private theorem euler_prod_pow (i : ι) (a : ι → ℕ) :
    (s i • b.dualDerivation i) (∏ j, s j ^ a j) = (a i : A) * ∏ j, s j ^ a j := by
  classical
  rw [smul_apply, smul_eq_mul,
    (b.dualDerivation i).apply_prod_pow_of_apply_eq (b.dualDerivation_apply_of_kaehlerD_eq hb i) a,
    ← Nat.cast_smul_eq_nsmul A, smul_eq_mul, mul_left_comm]
  rcases Nat.eq_zero_or_pos (a i) with ha | ha
  · simp [ha]
  · congr 1
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← mul_assoc, ← pow_succ', Pi.sub_apply,
      Pi.single_eq_same, Nat.sub_add_cancel ha, ← Finset.mul_prod_erase univ _ (mem_univ i)]
    congr 1
    refine prod_congr rfl fun j hj ↦ ?_
    simp [Pi.single_eq_of_ne (ne_of_mem_erase hj)]

omit [Fact p.Prime] in
include hb in
private theorem eulerLie_monomialForm (i : ι) (c : frobeniusImage R A p) (a : ι → ℕ)
    (S : Finset ι) : eulerLie b s i (monomialForm b s c a S) =
      weight a S i • monomialForm b s c a S := by
  have hc : (s i • b.dualDerivation i) (c : A) = 0 :=
    apply_eq_zero_of_mem_frobeniusImage p (CharP.cast_eq_zero A p) _ c.property
  rw [monomialForm, eulerLie_def, Derivation.deRhamLieDeriv_smul, ← eulerLie_def,
    eulerLie_basis hb, Derivation.leibniz, hc, euler_prod_pow hb, ← Nat.cast_smul_eq_nsmul A]
  simp only [smul_eq_mul, mul_zero, add_zero, smul_smul, ← add_smul]
  congr 1
  split_ifs with hi <;> simp [weight, hi] <;> ring

omit [Fact p.Prime] in
include hb in
private theorem eulerLie_pow_monomialForm (i : ι) (n : ℕ) (c : frobeniusImage R A p) (a : ι → ℕ)
    (S : Finset ι) : (eulerLie b s i ^ n) (monomialForm b s c a S) =
      weight a S i ^ n • monomialForm b s c a S := by
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
  exact Module.End.pow_apply_of_eq_smul
    ((eulerLie_monomialForm hb i c a S).trans (Nat.cast_smul_eq_nsmul R _ _).symm) n

include hb in
/-- An operator commuting with `d`, homotopic to the identity on closed forms, which projects onto
the forms of weight divisible by `p` in the coordinates of `T`. It is a product of operators
`1 - L ^ (p - 1)`, for `L` the Lie derivative along `s i ∂ᵢ`. -/
private theorem exists_weightProjection (T : Finset ι) :
    ∃ P : Module.End R (ExteriorAlgebra A Ω[A⁄R]),
      (∀ z, extDeriv R A (P z) = P (extDeriv R A z)) ∧
      (∀ z, extDeriv R A z = 0 → z - P z ∈ LinearMap.range (extDeriv R A)) ∧
      ∀ (c : frobeniusImage R A p) (a : ι → ℕ) (S : Finset ι), P (monomialForm b s c a S) =
        if ∀ i ∈ T, p ∣ weight a S i then monomialForm b s c a S else 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, by simp⟩
  | insert k T _ ih =>
    obtain ⟨P, hd, hP, hm⟩ := ih
    refine ⟨(1 - eulerLie b s k ^ (p - 1)) * P, fun z ↦ ?_, fun z hz ↦ ?_, fun c a S ↦ ?_⟩
    · simp [eulerLie_def, extDeriv_deRhamLieDeriv_pow, hd]
    · have hz' : extDeriv R A (P z) = 0 := by rw [hd, hz, map_zero]
      have h := deRhamLieDeriv_pow_sub_one_mem_range (s k • b.dualDerivation k) (p := p) hz'
      rw [← eulerLie_def] at h
      convert add_mem (hP z hz) h using 1
      simp [sub_add]
    · have h : (eulerLie b s k ^ (p - 1)) (monomialForm b s c a S) =
          if p ∣ weight a S k then 0 else monomialForm b s c a S := by
        rw [eulerLie_pow_monomialForm hb, ← Nat.cast_smul_eq_nsmul A, Nat.cast_pow,
          natCast_pow_sub_one_eq_ite]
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
/-- The combination `∑ S, β S • cartierForm S` with coefficients in the Frobenius image. -/
noncomputable def cartierSum :
    (Finset ι → frobeniusImage R A p) →+ ExteriorAlgebra A Ω[A⁄R] :=
  (Fintype.linearCombination (frobeniusImage R A p) (cartierForm b s p)).toAddMonoidHom

omit [Fact p.Prime] [CharP A p] in
/-- The value of `cartierSum` is the sum defining it. -/
theorem cartierSum_apply (β : Finset ι → frobeniusImage R A p) :
    cartierSum b s p β = ∑ S, (β S : A) • cartierForm b s p S :=
  Fintype.linearCombination_apply (frobeniusImage R A p) (cartierForm b s p) β

omit [Fact p.Prime] [CharP A p] in
/-- `cartierSum` takes the family with single value `c` at `S` to `c • cartierForm S`. -/
@[simp]
theorem cartierSum_single (S : Finset ι) (c : frobeniusImage R A p) :
    cartierSum b s p (Pi.single S c) = (c : A) • cartierForm b s p S := by
  rw [cartierSum, LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply_single]
  rfl

omit [Fact p.Prime] [CharP A p] in
private theorem smul_cartierForm (c : frobeniusImage R A p) (S : Finset ι) :
    (c : A) • cartierForm b s p S =
      monomialForm b s c (fun i ↦ if i ∈ S then p - 1 else 0) S := by
  rw [monomialForm, cartierForm_def, smul_smul]
  congr 2
  simp [pow_ite, prod_ite_mem]

omit [CharP A p] in
private theorem exists_monomialForm_eq {a : ι → ℕ} {S : Finset ι} (h : ∀ i, p ∣ weight a S i)
    (c : frobeniusImage R A p) :
    ∃ c' : frobeniusImage R A p, monomialForm b s c a S = (c' : A) • cartierForm b s p S := by
  have hp := (Fact.out : p.Prime).two_le
  have ha (i : ι) : a i = a i / p * p + if i ∈ S then p - 1 else 0 := by
    have hi := h i
    simp only [weight] at hi
    split_ifs at hi ⊢ with hS
    · have hmod : a i % p = p - 1 := by
        have hm := (Nat.modEq_sub_one_iff_dvd_add_one (by omega)).2 hi
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : p - 1 < p)] using hm
      rw [← hmod]
      exact (Nat.div_add_mod' (a i) p).symm
    · rw [add_zero] at hi
      have hmod : a i % p = 0 := Nat.modEq_zero_iff_dvd.2 hi
      rw [← hmod]
      exact (Nat.div_add_mod' (a i) p).symm
  refine ⟨c * ⟨_, pow_mem_frobeniusImage R A p (∏ i, s i ^ (a i / p))⟩, ?_⟩
  rw [smul_cartierForm, monomialForm, monomialForm]
  congr 1
  simp only [Subalgebra.coe_mul, mul_assoc, ← prod_pow, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_add, ← ha]

variable (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤)

omit [Fact p.Prime] [CharP A p] in
include hs in
private theorem mem_closure_monomialForm (z : ExteriorAlgebra A Ω[A⁄R]) :
    z ∈ AddSubgroup.closure {z | ∃ (c : frobeniusImage R A p) (a : ι → ℕ) (S : Finset ι),
      monomialForm b s c a S = z} := by
  rw [← b.ExteriorAlgebra.sum_repr z]
  refine sum_mem fun S _ ↦ ?_
  obtain ⟨q, hq⟩ := (MvPolynomial.aeval_surjective_iff_adjoin_range_eq_top.mpr hs)
    (b.ExteriorAlgebra.repr z S)
  rw [← hq, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', sum_smul]
  exact sum_mem fun v _ ↦ AddSubgroup.subset_closure ⟨_, v, S, rfl⟩

include hb hs in
/-- The projection onto the combinations of the forms `cartierForm S`. -/
private theorem exists_cartierProjection :
    ∃ P : Module.End R (ExteriorAlgebra A Ω[A⁄R]),
      (∀ z, extDeriv R A (P z) = P (extDeriv R A z)) ∧
      (∀ z, extDeriv R A z = 0 → z - P z ∈ LinearMap.range (extDeriv R A)) ∧
      (∀ z, ∃ β, cartierSum b s p β = P z) ∧
      ∀ β, P (cartierSum b s p β) = cartierSum b s p β := by
  obtain ⟨P, hd, hP, hm⟩ := exists_weightProjection (p := p) hb univ
  refine ⟨P, hd, hP, fun z ↦ ?_, fun β ↦ ?_⟩
  · rw [← AddMonoidHom.mem_range]
    induction mem_closure_monomialForm (p := p) (b := b) hs z using
      AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨c, a, S, rfl⟩ := hz
      rw [hm]
      split_ifs with h
      · obtain ⟨c', hc'⟩ := exists_monomialForm_eq (b := b) (s := s)
          (fun i ↦ h i (mem_univ i)) c
        exact ⟨Pi.single S c', by rw [cartierSum_single, hc']⟩
      · exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | neg y _ hy => rw [map_neg]; exact neg_mem hy
  · rw [cartierSum_apply, map_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [smul_cartierForm, hm, ite_eq_left fun i _ ↦ ?_]
    have := (Fact.out : p.Prime).one_le
    by_cases hi : i ∈ S <;> simp [weight, hi, Nat.sub_add_cancel this]

omit [Fact p.Prime] in
include hb in
/-- The combinations `∑ S, β S • cartierForm S` are closed. -/
theorem cartierSum_mem_cycles (β : Finset ι → frobeniusImage R A p) :
    cartierSum b s p β ∈ (isDGAlgebra R A).cycles := by
  rw [cartierSum_apply]
  refine sum_mem fun S _ ↦ (IsDGAlgebra.mem_cycles _).2 ?_
  rw [extDeriv_smul, (IsDGAlgebra.mem_cycles _).1 (cartierForm_mem_cycles hb S),
    apply_eq_zero_of_mem_frobeniusImage p (CharP.cast_eq_zero A p) _ (β S).property, map_zero,
    zero_mul, smul_zero, add_zero]

include hb in
/-- The forms `(∏ i ∈ S, s i ^ (p - 1)) ds_S` are linearly independent over the Frobenius image. -/
theorem cartierSum_injective : Function.Injective (cartierSum (R := R) b s p) := by
  refine (injective_iff_map_eq_zero _).2 fun β hβ ↦ funext fun S ↦ Subtype.ext ?_
  have hS : (β S : A) * ∏ i ∈ S, s i ^ (p - 1) = 0 := by
    have h := congr(b.ExteriorAlgebra.repr $hβ S)
    simpa [cartierSum_apply, cartierForm_def, smul_smul, Finsupp.single_apply] using h
  obtain ⟨φ, hφ, hpow⟩ := exists_pMonomialOperators (p := p) (D := b.dualDerivation) (x := s)
    fun i j ↦ by simp only [b.dualDerivation_apply_of_kaehlerD_eq hb, eq_comm]
  let γ : ι →₀ Fin p := Finsupp.equivFunOnFinite.symm fun i ↦
    if i ∈ S then ⟨p - 1, Nat.sub_one_lt (NeZero.ne p)⟩ else 0
  have hγ : pMonomial p s γ = ∏ i ∈ S, s i ^ (p - 1) := by
    rw [pMonomial_eq_fintype_prod, ← prod_subset (subset_univ S) fun i _ hi ↦ by simp [γ, hi]]
    exact prod_congr rfl fun i hi ↦ by simp [γ, hi]
  have h := congr(φ γ $hS)
  rwa [map_mul_of_mem_frobeniusImage (φ γ) (hpow γ) (β S).property, ← hγ, hφ, ite_eq_left rfl,
    mul_one, map_zero] at h

include hb hs in
/-- Every closed form is cohomologous to a combination of the forms `cartierForm S`. -/
theorem exists_sub_cartierSum_mem_range {z : ExteriorAlgebra A Ω[A⁄R]}
    (hz : extDeriv R A z = 0) :
    ∃ β, z - cartierSum b s p β ∈ LinearMap.range (extDeriv R A) := by
  obtain ⟨P, -, hP, hβ, -⟩ := exists_cartierProjection (p := p) hb hs
  obtain ⟨β, h⟩ := hβ z
  exact ⟨β, h ▸ hP z hz⟩

include hb hs in
/-- A combination of the forms `cartierForm S` is exact only if its coefficients vanish. -/
theorem eq_zero_of_cartierSum_mem_range {β : Finset ι → frobeniusImage R A p}
    (h : cartierSum b s p β ∈ LinearMap.range (extDeriv R A)) : β = 0 := by
  obtain ⟨P, hd, -, hP, hPβ⟩ := exists_cartierProjection (p := p) hb hs
  obtain ⟨η, hη⟩ := h
  obtain ⟨γ, hγ⟩ := hP η
  refine cartierSum_injective hb ?_
  rw [map_zero, ← hPβ, ← hη, ← hd, ← hγ]
  exact (IsDGAlgebra.mem_cycles _).1 (cartierSum_mem_cycles hb γ)

/-! ### The Cartier isomorphism -/

/-- **The Cartier isomorphism in coordinates.** The classes of the forms
`(∏ i ∈ S, s i ^ (p - 1)) ds_S`, for `S` a set of coordinates, freely generate the de Rham
cohomology of `A` over the Frobenius image `R[A ^ p]`. -/
noncomputable def cartierEquiv (hb : ∀ i, D R A (s i) = b i)
    (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤) :
    (Finset ι → frobeniusImage R A p) ≃+ (isDGAlgebra R A).Cohomology :=
  .ofBijective ((Ideal.Quotient.mk (isDGAlgebra R A).boundaries.asIdeal).toAddMonoidHom.comp
    ((cartierSum b s p).codRestrict _ (cartierSum_mem_cycles hb))) <| by
  refine ⟨(injective_iff_map_eq_zero _).2 fun β hβ ↦ ?_, fun x ↦ ?_⟩
  · exact eq_zero_of_cartierSum_mem_range hb hs
      ((IsDGAlgebra.mem_boundaries _).1 ((IsDGAlgebra.quotientMk_eq_zero_iff _).1 hβ))
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨β, hβ⟩ := exists_sub_cartierSum_mem_range (p := p) hb hs
      ((IsDGAlgebra.mem_cycles _).1 z.property)
    exact ⟨β, ((IsDGAlgebra.quotientMk_eq_quotientMk_iff _).2 hβ).symm⟩

/-- The Cartier isomorphism sends `β` to the class of `∑ S, β S • cartierForm S`. -/
theorem cartierEquiv_apply (β : Finset ι → frobeniusImage R A p) :
    cartierEquiv hb hs β =
      Ideal.Quotient.mk _ ⟨cartierSum b s p β, cartierSum_mem_cycles hb β⟩ := (rfl)

/-- The Cartier isomorphism is linear over the Frobenius image `R[A ^ p]`. -/
theorem cartierEquiv_smul (c : frobeniusImage R A p) (β : Finset ι → frobeniusImage R A p) :
    cartierEquiv hb hs (c • β) =
      Ideal.Quotient.mk _
        ⟨algebraMap A (ExteriorAlgebra A Ω[A⁄R]) c,
          algebraMap_mem_cycles_of_mem_frobeniusImage c⟩ *
        cartierEquiv hb hs β := by
  rw [cartierEquiv_apply, cartierEquiv_apply, ← map_mul]
  congr 1
  refine Subtype.ext ?_
  simp only [Subalgebra.coe_mul, cartierSum_apply, Pi.smul_apply, smul_eq_mul, mul_smul,
    ← smul_sum]
  rw [Algebra.smul_def]

/-- The Cartier isomorphism sends the single-coordinate family `Pi.single S c` to the class of
`c • cartierForm b s p S`. -/
@[simp]
theorem cartierEquiv_single (S : Finset ι) (c : frobeniusImage R A p) :
    cartierEquiv hb hs (Pi.single S c) =
      Ideal.Quotient.mk _
        ⟨(c : A) • cartierForm b s p S,
          by rw [← cartierSum_single]; exact cartierSum_mem_cycles hb _⟩ := by
  rw [cartierEquiv_apply]
  congr 1
  exact Subtype.ext (cartierSum_single S c)

/-- The Cartier basis class `cartierEquiv hb hs (Pi.single S c)` has cohomological degree `#S`. -/
theorem cartierEquiv_single_mem_cohomologyGrading (S : Finset ι) (c : frobeniusImage R A p) :
    cartierEquiv hb hs (Pi.single S c) ∈ (isDGAlgebra R A).cohomologyGrading #S := by
  rw [cartierEquiv_single, (isDGAlgebra R A).mem_cohomologyGrading]
  refine ⟨_, ?_, rfl⟩
  exact ExteriorAlgebra.mem_restrictScalarsIntegerGrading_natCast.mpr
    (Submodule.smul_mem _ _ (cartierForm_mem_exteriorPower b s p S))

/-- In coordinates, the inverse Cartier operator raises the coefficients to the `p`-th power. -/
theorem inverseCartier_eq_cartierEquiv (x : ExteriorAlgebra A Ω[A⁄R]) :
    inverseCartier p R A x = cartierEquiv hb hs fun S ↦
      ⟨b.ExteriorAlgebra.repr x S ^ p, pow_mem_frobeniusImage R A p _⟩ := by
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x, map_sum]
  rw [cartierEquiv_apply]
  simp_rw [inverseCartier_smul, inverseCartier_basis hb, inverseCartier_algebraMap, ← map_mul]
  rw [← map_sum]
  congr 1
  refine Subtype.ext ?_
  simp [cartierSum_apply, Algebra.smul_def]

omit [LinearOrder ι] [Fintype ι] in
include hb hs in
/-- **The Cartier isomorphism.** Let `A` be a reduced `R`-algebra of prime characteristic `p` such
that every element of `R` is a `p`-th power in `A`, for instance over a perfect ring `R`. If
`Ω[A⁄R]` has a finite basis of exact differentials `ds_i` and the `s_i` generate `A` over its
Frobenius image, then the inverse Cartier operator is bijective. -/
theorem bijective_inverseCartier [Finite ι] [IsReduced A]
    (hR : ∀ r : R, ∃ a : A, a ^ p = algebraMap R A r) :
    Function.Bijective (inverseCartier p R A) := by
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  refine ⟨fun x y h ↦ b.ExteriorAlgebra.ext_elem fun S ↦ ?_, fun y ↦ ?_⟩
  · rw [inverseCartier_eq_cartierEquiv hb hs, inverseCartier_eq_cartierEquiv hb hs,
      EmbeddingLike.apply_eq_iff_eq] at h
    exact frobenius_inj A p (congrArg Subtype.val (congrFun h S))
  · obtain ⟨β, rfl⟩ := (cartierEquiv hb hs).surjective y
    choose a ha using fun S ↦ exists_pow_eq_of_mem_frobeniusImage hR (β S)
    refine ⟨b.ExteriorAlgebra.equivFun.symm a, ?_⟩
    rw [inverseCartier_eq_cartierEquiv hb hs]
    congr 1
    funext S
    refine Subtype.ext ?_
    rw [← ha, ← b.ExteriorAlgebra.equivFun_apply, LinearEquiv.apply_symm_apply]

omit [LinearOrder ι] [Fintype ι] in
include hb in
/-- **The Cartier isomorphism for algebras of finite type over the Frobenius image.** Let `A` be a
reduced `R`-algebra of prime characteristic `p` that is of finite type over `frobeniusImage R A p`
and such that every element of `R` is a `p`-th power in `A`. If `Ω[A⁄R]` has a finite basis of
exact differentials, as for étale coordinates on a smooth algebra or its local rings, then the
inverse Cartier operator is bijective. -/
theorem bijective_inverseCartier_of_finiteType [Finite ι] [IsReduced A]
    [Algebra.FiniteType (frobeniusImage R A p) A]
    (hR : ∀ r : R, ∃ a : A, a ^ p = algebraMap R A r) :
    Function.Bijective (inverseCartier p R A) :=
  bijective_inverseCartier hb (adjoin_frobeniusImage_eq_top p <| by
    rw [← Set.range_comp, Function.comp_def]
    simpa only [hb] using b.span_eq) hR

end TauCeti.KaehlerDeRham
