/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.RingTheory.Derivation.Frobenius
public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.RingTheory.Derivation.PMonomialOperator
import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
import TauCeti.RingTheory.Kaehler.DualDerivation
import TauCeti.RingTheory.Kaehler.Frobenius.Generation

/-!
# The Cartier isomorphism in coordinates

Let `A` be an `R`-algebra of prime characteristic `p`, with Frobenius image `A' = R[A ^ p]`. Assume
that `Ω[A⁄R]` has a finite basis of exact differentials `ds_i` and that the `s_i` generate `A` over
`A'`. The second condition holds when `A` is of finite type over `R`
(`TauCeti.adjoin_frobeniusImage_eq_top`), so both hold for étale coordinates on a smooth algebra.

This file proves the **Cartier isomorphism** for `A`: the de Rham cohomology of `A` over `R` is
free over `A'` on the classes of `θ_S = (∏ i ∈ S, s i ^ (p - 1)) ds_S`, for `S` a set of
coordinates. The class of `θ_S` is the image of `ds_S` under the inverse Cartier operator `C⁻¹`.
If `A` is reduced and `A'` consists of `p`-th powers, for instance if `R` is perfect, then
`C⁻¹ : Ω• → H(Ω•)` is bijective.

The case of a polynomial algebra, with a basis over `R` instead of `A'`, is in
`TauCeti.RingTheory.Kaehler.DeRham.Cartier.Isomorphism`.

## Main definitions

* `TauCeti.KaehlerDeRham.cartierForm b s p S`: the closed form `θ_S`.
* `TauCeti.KaehlerDeRham.cartierEquiv`: the Cartier isomorphism, `β ↦ [∑ S, β S • θ_S]` for
  coefficients `β S ∈ A'`.

## Main results

* `TauCeti.KaehlerDeRham.inverseCartier_basis`: `C⁻¹ (ds_S) = [θ_S]`.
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

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [LinearOrder ι]
  (b : Module.Basis ι A Ω[A⁄R]) (s : ι → A)

/-! ### Euler derivations and weights -/

/-- The Lie derivative along the Euler derivation `s i ∂ᵢ`. -/
private noncomputable abbrev eulerLie (i : ι) : Module.End R (ExteriorAlgebra A Ω[A⁄R]) :=
  (s i • b.dualDerivation i).deRhamLieDeriv (s i • b.dualDerivation i).D_apply_algebraMap_eq_zero

variable {b s} (hb : ∀ i, D R A (s i) = b i)

include hb in
private theorem eulerLie_basis (i : ι) (S : Finset ι) :
    eulerLie b s i (b.ExteriorAlgebra S) = (if i ∈ S then 1 else 0 : A) • b.ExteriorAlgebra S := by
  have h (l : List ι) : eulerLie b s i ((l.map fun j ↦ ExteriorAlgebra.ι A (b j)).prod) =
      (l.count i : A) • (l.map fun j ↦ ExteriorAlgebra.ι A (b j)).prod := by
    induction l with
    | nil => simp
    | cons j l ih =>
      have hj : eulerLie b s i (ExteriorAlgebra.ι A (b j)) =
          (if j = i then 1 else 0 : A) • ExteriorAlgebra.ι A (b j) := by
        rw [← hb, Derivation.deRhamLieDeriv_ι, Derivation.kaehlerLieDeriv_D, smul_apply,
          b.dualDerivation_apply_of_kaehlerD_eq hb]
        split_ifs with h <;> simp [h]
      rw [List.map_cons, List.prod_cons, Derivation.deRhamLieDeriv_mul, ih, hj, List.count_cons]
      simp only [smul_mul_assoc, mul_smul_comm, ← add_smul, beq_iff_eq]
      congr 1
      split_ifs <;> simp [add_comm]
  have hcount : S.sort.count i = if i ∈ S then 1 else 0 := by
    split_ifs with hi
    · exact List.count_eq_one_of_mem (sort_nodup _ _) ((mem_sort _).2 hi)
    · exact List.count_eq_zero_of_not_mem (by simpa using hi)
  rw [b.exteriorAlgebra_eq_prod_map_sort, List.map_map, Function.comp_def, h, hcount]
  split_ifs <;> simp

variable [Fintype ι] {p : ℕ} [Fact p.Prime] [CharP A p]

variable (b s) in
/-- The form `c s^a ds_S` with `c` in the Frobenius image. -/
private noncomputable def monomialForm (c : frobeniusImage R A p) (a : ι → ℕ) (S : Finset ι) :
    ExteriorAlgebra A Ω[A⁄R] :=
  ((c : A) * ∏ j, s j ^ a j) • b.ExteriorAlgebra S

/-- The weight of `s^a ds_S` in the coordinate `i`. -/
private def weight (a : ι → ℕ) (S : Finset ι) (i : ι) : ℕ :=
  a i + if i ∈ S then 1 else 0

omit [LinearOrder ι] [Fintype ι] [Fact p.Prime] [CharP A p] in
include hb in
private theorem euler_prod_pow [DecidableEq ι] (i : ι) (a : ι → ℕ) (T : Finset ι) :
    (s i • b.dualDerivation i) (∏ j ∈ T, s j ^ a j) =
      (if i ∈ T then (a i : A) else 0) * ∏ j ∈ T, s j ^ a j := by
  have h (j : ι) (n : ℕ) : (s i • b.dualDerivation i) (s j ^ n) =
      (if i = j then (n : A) else 0) * s j ^ n := by
    rw [Derivation.leibniz_pow, smul_apply, b.dualDerivation_apply_of_kaehlerD_eq hb]
    rcases eq_or_ne i j with rfl | hij
    · rcases n with _ | n
      · simp
      · simp [pow_succ]
    · simp [hij, hij.symm]
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [prod_insert hj, Derivation.leibniz, ih, h]
    rcases eq_or_ne i j with rfl | hij
    · simp [hj]
      ring
    · simp [hij, mul_left_comm]

omit [Fact p.Prime] in
include hb in
private theorem eulerLie_monomialForm (i : ι) (c : frobeniusImage R A p) (a : ι → ℕ)
    (S : Finset ι) : eulerLie b s i (monomialForm b s c a S) =
      weight a S i • monomialForm b s c a S := by
  have hc : (s i • b.dualDerivation i) (c : A) = 0 :=
    apply_eq_zero_of_mem_frobeniusImage p (CharP.cast_eq_zero A p) _ c.property
  rw [monomialForm, Derivation.deRhamLieDeriv_smul, eulerLie_basis hb, Derivation.leibniz, hc,
    euler_prod_pow hb, ← Nat.cast_smul_eq_nsmul A]
  simp only [mem_univ, ite_true, smul_eq_mul, mul_zero, add_zero, smul_smul, ← add_smul]
  congr 1
  split_ifs with hi <;> simp [weight, hi] <;> ring

omit [Fact p.Prime] in
include hb in
private theorem eulerLie_pow_monomialForm (i : ι) (n : ℕ) (c : frobeniusImage R A p) (a : ι → ℕ)
    (S : Finset ι) : (eulerLie b s i ^ n) (monomialForm b s c a S) =
      weight a S i ^ n • monomialForm b s c a S := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_nsmul,
      eulerLie_monomialForm hb, smul_smul, pow_succ]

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
    have hL (n : ℕ) (z) : extDeriv R A ((eulerLie b s k ^ n) z) =
        (eulerLie b s k ^ n) (extDeriv R A z) :=
      LinearMap.congr_fun (Commute.pow_right (a := extDeriv R A)
        (LinearMap.ext fun x ↦ Derivation.extDeriv_deRhamLieDeriv _ _ x) n).eq z
    obtain ⟨n, hn⟩ : ∃ n, p - 1 = n + 1 :=
      ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
    refine ⟨(1 - eulerLie b s k ^ (p - 1)) * P, fun z ↦ ?_, fun z hz ↦ ?_, fun c a S ↦ ?_⟩
    · simp [hL, hd]
    · have hz' : extDeriv R A (P z) = 0 := by rw [hd, hz, map_zero]
      have h : (eulerLie b s k ^ (p - 1)) (P z) ∈ LinearMap.range (extDeriv R A) := by
        refine ⟨(eulerLie b s k ^ n) (contractLeft
          (s k • b.dualDerivation k).liftKaehlerDifferential (P z)), ?_⟩
        rw [hL, hn, pow_succ, mul_apply_eq_comp,
          Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_add, hz', map_zero, add_zero]
      convert add_mem (hP z hz) h using 1
      simp [sub_add]
    · have hfermat : (weight a S k : A) ^ (p - 1) = if p ∣ weight a S k then 0 else 1 := by
        have h := congrArg (ZMod.castHom (dvd_refl p) A)
          (ZMod.pow_card_sub_one (weight a S k : ZMod p))
        rw [map_pow, map_natCast] at h
        rw [h]
        by_cases hd : p ∣ weight a S k <;> simp [hd, ZMod.natCast_eq_zero_iff]
      have h : (eulerLie b s k ^ (p - 1)) (monomialForm b s c a S) =
          if p ∣ weight a S k then 0 else monomialForm b s c a S := by
        rw [eulerLie_pow_monomialForm hb, ← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, hfermat]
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
/-- The closed form `(∏ i ∈ S, s i ^ (p - 1)) ds_S`, which represents the image of `ds_S` under the
inverse Cartier operator. -/
noncomputable def cartierForm (S : Finset ι) : ExteriorAlgebra A Ω[A⁄R] :=
  (∏ i ∈ S, s i ^ (p - 1)) • b.ExteriorAlgebra S

variable (b s p) in
/-- The combination `∑ S, β S • cartierForm S` with coefficients in the Frobenius image. -/
noncomputable def cartierSum :
    (Finset ι → frobeniusImage R A p) →+ ExteriorAlgebra A Ω[A⁄R] where
  toFun β := ∑ S, (β S : A) • cartierForm b s p S
  map_zero' := by simp
  map_add' β γ := by simp [add_smul, sum_add_distrib]

omit [Fact p.Prime] [CharP A p] in
/-- The value of `cartierSum` is the sum defining it. -/
theorem cartierSum_apply (β : Finset ι → frobeniusImage R A p) :
    cartierSum b s p β = ∑ S, (β S : A) • cartierForm b s p S := (rfl)

omit [Fact p.Prime] [CharP A p] in
/-- `cartierSum` takes the family with single value `c` at `S` to `c • cartierForm S`. -/
theorem cartierSum_single (S : Finset ι) (c : frobeniusImage R A p) :
    cartierSum b s p (Pi.single S c) = (c : A) • cartierForm b s p S := by
  rw [cartierSum_apply, sum_eq_single S (fun T _ hT ↦ by simp [hT]) (by simp), Pi.single_eq_same]

omit [Fact p.Prime] [CharP A p] in
private theorem smul_cartierForm (c : frobeniusImage R A p) (S : Finset ι) :
    (c : A) • cartierForm b s p S =
      monomialForm b s c (fun i ↦ if i ∈ S then p - 1 else 0) S := by
  rw [monomialForm, cartierForm, smul_smul]
  congr 2
  simp [pow_ite, prod_ite_mem]

omit [CharP A p] in
private theorem exists_monomialForm_eq {a : ι → ℕ} {S : Finset ι} (h : ∀ i, p ∣ weight a S i)
    (c : frobeniusImage R A p) :
    ∃ c' : frobeniusImage R A p, monomialForm b s c a S = (c' : A) • cartierForm b s p S := by
  have hp := (Fact.out : p.Prime).two_le
  have ha (i : ι) : a i = a i / p * p + if i ∈ S then p - 1 else 0 := by
    obtain ⟨q, hq⟩ := h i
    simp only [weight] at hq
    have := Nat.div_add_mod' (a i) p
    split_ifs at hq ⊢ with hi
    · obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by rcases q with _ | q <;> simp_all⟩
      have h₁ : a i = p - 1 + p * q := by rw [mul_add] at hq; omega
      rw [h₁, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      ring
    · rw [add_zero] at hq ⊢
      rw [hq, Nat.mul_div_cancel_left _ (by omega), mul_comm]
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
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial ι (frobeniusImage R A p),
      MvPolynomial.aeval s q = b.ExteriorAlgebra.repr z S := by
    rw [← AlgHom.mem_range, ← Algebra.adjoin_range_eq_range_aeval, hs]
    exact Algebra.mem_top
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
  · change P z ∈ (cartierSum b s p).range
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

omit [Fintype ι] [Fact p.Prime] [CharP A p] in
/-- The form `(∏ i ∈ S, s i ^ (p - 1)) ds_S` has degree the cardinality of `S`. -/
theorem cartierForm_mem_exteriorPower (S : Finset ι) :
    cartierForm b s p S ∈ ⋀[A]^#S Ω[A⁄R] := by
  refine Submodule.smul_mem _ _ ?_
  rw [ExteriorAlgebra.basis_eq_coe_basis _ (⟨S, rfl⟩ : Set.powersetCard ι #S)]
  exact SetLike.coe_mem _

omit [Fintype ι] [Fact p.Prime] [CharP A p] in
include hb in
private theorem cartierForm_eq_prod (S : Finset ι) : cartierForm b s p S =
    (S.sort.map fun j ↦ s j ^ (p - 1) • ExteriorAlgebra.ι A (D R A (s j))).prod := by
  have h (l : List ι) : (l.map fun j ↦ s j ^ (p - 1) • ExteriorAlgebra.ι A (D R A (s j))).prod =
      (l.map fun j ↦ s j ^ (p - 1)).prod •
        (l.map fun j ↦ ExteriorAlgebra.ι A (D R A (s j))).prod := by
    induction l with
    | nil => simp
    | cons j l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  have hprod : (S.sort.map fun j ↦ s j ^ (p - 1)).prod = ∏ j ∈ S, s j ^ (p - 1) := by
    rw [Finset.prod_eq_multiset_prod, ← sort_eq S (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]
  rw [h, hprod, cartierForm, b.exteriorAlgebra_eq_prod_map_sort, List.map_map]
  simp only [Function.comp_def, hb]

omit [Fintype ι] [Fact p.Prime] [CharP A p] in
include hb in
/-- The forms `(∏ i ∈ S, s i ^ (p - 1)) ds_S` are closed. -/
theorem cartierForm_mem_cycles (S : Finset ι) :
    cartierForm b s p S ∈ (isDGAlgebra R A).cycles := by
  rw [cartierForm_eq_prod hb]
  refine Subalgebra.list_prod_mem _ fun ω hω ↦ ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hω
  exact pow_smul_ι_D_mem_cycles (s j) (p - 1)

omit [Fintype ι] in
include hb in
/-- The inverse Cartier operator sends `ds_S` to the class of `(∏ i ∈ S, s i ^ (p - 1)) ds_S`. -/
theorem inverseCartier_basis (S : Finset ι) :
    inverseCartier p R A (b.ExteriorAlgebra S) =
      Ideal.Quotient.mk _ ⟨cartierForm b s p S, cartierForm_mem_cycles hb S⟩ := by
  have h : (⟨cartierForm b s p S, cartierForm_mem_cycles hb S⟩ : (isDGAlgebra R A).cycles) =
      (S.sort.map fun j ↦ (⟨_, pow_smul_ι_D_mem_cycles (R := R) (s j) (p - 1)⟩ :
        (isDGAlgebra R A).cycles)).prod := by
    refine Subtype.ext ?_
    refine (cartierForm_eq_prod hb S).trans ?_
    rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
    rfl
  rw [h, b.exteriorAlgebra_eq_prod_map_sort, map_list_prod, map_list_prod, List.map_map,
    List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply, ← hb]
  exact inverseCartier_ι_D p R A (s j)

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
    simpa [cartierSum_apply, cartierForm, smul_smul, Finsupp.single_apply] using h
  obtain ⟨φ, hφ, hpow⟩ := exists_pMonomialOperators (p := p) (D := b.dualDerivation) (x := s)
    fun i j ↦ by simp only [b.dualDerivation_apply_of_kaehlerD_eq hb, eq_comm]
  let γ : ι →₀ Fin p := Finsupp.equivFunOnFinite.symm fun i ↦
    if i ∈ S then ⟨p - 1, Nat.sub_one_lt (NeZero.ne p)⟩ else 0
  have hγ : pMonomial p s γ = ∏ i ∈ S, s i ^ (p - 1) := by
    rw [pMonomial_eq_fintype_prod, ← prod_subset (subset_univ S) fun i _ hi ↦ by simp [γ, hi]]
    exact prod_congr rfl fun i hi ↦ by simp [γ, hi]
  have hmul (c : A) (hc : c ∈ frobeniusImage R A p) (f : A) : φ γ (c * f) = c * φ γ f := by
    induction hc using frobeniusImage_induction generalizing f with
    | pow a => exact hpow γ a f
    | algebraMap r => rw [← Algebra.smul_def, LinearMap.map_smul, Algebra.smul_def]
    | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_mul]
    | mul x y _ _ hx hy => rw [mul_assoc, hx, hy, mul_assoc]
  have h := congr(φ γ $hS)
  rwa [hmul _ (β S).property, ← hγ, hφ, ite_eq_left rfl, mul_one, map_zero] at h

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
  have hpow (c : frobeniusImage R A p) : ∃ a : A, a ^ p = c := by
    obtain ⟨c, hc⟩ := c
    induction hc using frobeniusImage_induction with
    | pow a => exact ⟨a, rfl⟩
    | algebraMap r => exact hR r
    | add x y _ _ hx hy =>
      obtain ⟨⟨a, rfl⟩, ⟨c, rfl⟩⟩ := And.intro hx hy
      exact ⟨a + c, add_pow_char ..⟩
    | mul x y _ _ hx hy =>
      obtain ⟨⟨a, rfl⟩, ⟨c, rfl⟩⟩ := And.intro hx hy
      exact ⟨a * c, mul_pow ..⟩
  refine ⟨fun x y h ↦ b.ExteriorAlgebra.ext_elem fun S ↦ ?_, fun y ↦ ?_⟩
  · rw [inverseCartier_eq_cartierEquiv hb hs, inverseCartier_eq_cartierEquiv hb hs,
      EmbeddingLike.apply_eq_iff_eq] at h
    exact frobenius_inj A p (congrArg Subtype.val (congrFun h S))
  · obtain ⟨β, rfl⟩ := (cartierEquiv hb hs).surjective y
    choose a ha using fun S ↦ hpow (β S)
    refine ⟨b.ExteriorAlgebra.equivFun.symm a, ?_⟩
    rw [inverseCartier_eq_cartierEquiv hb hs]
    congr 1
    funext S
    refine Subtype.ext ?_
    rw [← ha, ← b.ExteriorAlgebra.equivFun_apply, LinearEquiv.apply_symm_apply]

omit [LinearOrder ι] [Fintype ι] in
include hb in
/-- **The Cartier isomorphism for algebras of finite type.** Let `A` be a reduced `R`-algebra of
finite type and of prime characteristic `p` such that every element of `R` is a `p`-th power in
`A`. If `Ω[A⁄R]` has a basis of exact differentials, as for étale coordinates on a smooth algebra,
then the inverse Cartier operator is bijective. -/
theorem bijective_inverseCartier_of_finiteType [Finite ι] [IsReduced A] [Algebra.FiniteType R A]
    (hR : ∀ r : R, ∃ a : A, a ^ p = algebraMap R A r) :
    Function.Bijective (inverseCartier p R A) :=
  bijective_inverseCartier hb (adjoin_frobeniusImage_eq_top p <| by
    rw [← Set.range_comp, Function.comp_def]
    simpa only [hb] using b.span_eq) hR

end TauCeti.KaehlerDeRham
