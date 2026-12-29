/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Data.Finsupp.Factorial
import TauCeti.Data.Multiset.Count.Factorial
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Ideal.Operations

/-!
# Derivatives of monomials in a dual family

Let `J` be an ideal of a commutative algebra `A`, and let `D₁, …, D_ℓ` be derivations of `A` and
`Q₁, …, Q_ℓ` elements of `J` forming a *dual family* modulo `J`:

`D_i Q_j ≡ δ_{ij} mod J`.

Index the monomials in the `Q_j` by multisets `m` of indices, `Q^m = ∏_{j ∈ m} Q_j`, so that
`Q^m ∈ J ^ |m|`. A derivation `D_i` then acts on `P Q^m` modulo `J ^ |m|` as the partial
derivative in `Q_i` (`Derivation.apply_mul_prod_map_sub_nsmul_mem_pow`):

`D_i (P Q^m) ≡ m_i P Q^{m - i} mod J ^ |m|`,

where `m_i` is the multiplicity of `i` in `m`. Iterating, and since derivations lower powers of `J`
by at most one, a product of derivations `D_{i₁} ⋯ D_{i_s}` with `s ≤ |m|` sends `P Q^m` modulo `J`
to `m! P` when the multiset `{i₁, …, i_s}` is `m`, and to `0` otherwise, where
`m! = ∏_i (m_i)!` (W00, Lemma 8.16): only the term in which every derivation is spent on a
different factor `Q_j` survives modulo `J`.

This is the algebra behind Wüstholz's lemma in the form of W00, Theorem 8.18. Let `K` be a field of
characteristic zero, `A` a `K`-algebra, `I` an ideal such that every product of at most `S₀` of
the derivations `D_i` maps `I` into `J`, and `E` a `K`-subspace of `A` meeting `J` only in `0`.
Then the products `P Q^m`, for `P ∈ E` and multisets `m` with `|m| ≤ S₀`, are linearly independent
modulo `I` (`Derivation.eq_zero_of_sum_mul_prod_map_mem`): in a nontrivial relation, apply the
derivations of a multiset `m₀` of minimal size with nonzero coefficient; by the lemma above, the
result is `m₀! P_{m₀}` modulo `J`, which lies in `J` by the hypothesis on `I` and in `E`, so
`P_{m₀} = 0`. Counting dimensions, if a subspace `F` of `A` contains these products for the
multisets of a finite set `𝒜`, then `#𝒜 · dim E ≤ dim (F + I) / I`
(`Derivation.card_mul_finrank_le_finrank_map`). In Wüstholz's lemma, `J` is the ideal of a finite
union of translates of an algebraic subgroup `G*`, the `D_i` are invariant derivations along
directions transverse to `G*`, `I` is an ideal whose elements vanish to order `> S₀` along these
directions on that union, and the multisets of size at most `S₀` in `ℓ` indices number
`binom(S₀ + ℓ, ℓ)`.

## Main results

* `Derivation.apply_mul_prod_map_sub_nsmul_mem_pow`:
  `D_i (P Q^m) ≡ m_i P Q^{m - i} mod J ^ |m|`.
* `Derivation.list_prod_apply_mul_prod_map_sub_mem`: W00, Lemma 8.16.
* `Derivation.exists_mem_nsmul_eq_mul_of_mul_prod_map_eq_zero`: if every `D_i` kills `c` and
  `c Q^m = 0`, then `m! c ∈ c J`.
* `Derivation.eq_zero_of_sum_mul_prod_map_mem`: the products `P Q^m`, `P ∈ E`, `|m| ≤ S₀`, are
  linearly independent modulo `I`.
* `Derivation.card_mul_finrank_le_finrank_map`: the resulting dimension count.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §8.3.2, Lemma 8.16, and §8.3.3, Theorem 8.18 (chapter by D. Roy).
* G. Wüstholz, *Multiplicity estimates on group varieties*, Ann. of Math. (2) 129 (1989),
  471–500.
-/

public section

open Module

namespace Derivation

variable {R A ι : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- A monomial `Q^m` in elements of an ideal `J` lies in `J ^ |m|`. -/
private theorem prod_map_mem_pow {J : Ideal A} {Q : ι → A} (hQ : ∀ j, Q j ∈ J)
    (m : Multiset ι) : (m.map Q).prod ∈ J ^ Multiset.card m := by
  simpa using Ideal.multiset_prod_mem_pow (s := m.map Q) (by simpa using fun j _ ↦ hQ j)

variable [DecidableEq ι]

/-- **A derivation acts on monomials in a dual family as a partial derivative.** Let `Q_j ∈ J` and
let `D` be a derivation with `D Q_j ≡ δ_{ij} mod J` for all `j`. Then for every `P` and every
multiset `m` of indices, `D (P Q^m) ≡ m_i P Q^{m - i} mod J ^ |m|`, where `Q^m = ∏_{j ∈ m} Q_j` and
`m_i` is the multiplicity of `i` in `m`. -/
theorem apply_mul_prod_map_sub_nsmul_mem_pow (D : Derivation R A A) {J : Ideal A} {Q : ι → A}
    (hQ : ∀ j, Q j ∈ J) {i : ι} (hDQ : ∀ j, D (Q j) - (if i = j then 1 else 0) ∈ J) (P : A)
    (m : Multiset ι) :
    D (P * (m.map Q).prod) - m.count i • (P * ((m.erase i).map Q).prod) ∈
      J ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons j m ih =>
    have hX := Ideal.mul_mem_left _ P (prod_map_mem_pow hQ m)
    -- `D (Q_j X) = Q_j D X + X D Q_j` with `X = P Q^m`; compare each term with its main part
    have key : D (P * ((j ::ₘ m).map Q).prod) -
        (j ::ₘ m).count i • (P * (((j ::ₘ m).erase i).map Q).prod) =
          Q j * (D (P * (m.map Q).prod) - m.count i • (P * ((m.erase i).map Q).prod)) +
            P * (m.map Q).prod * (D (Q j) - if i = j then 1 else 0) := by
      rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, D.leibniz, smul_eq_mul,
        smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [Multiset.count_cons_self, Multiset.erase_cons_head, ite_eq_left rfl]
        by_cases him : i ∈ m
        · rw [← Multiset.prod_map_erase him]
          simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
        · rw [Multiset.count_eq_zero.mpr him]
          simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
          ring
      · rw [Multiset.count_cons_of_ne hij, Multiset.erase_cons_tail _ (Ne.symm hij),
          ite_eq_right hij, Multiset.map_cons, Multiset.prod_cons]
        simp only [nsmul_eq_mul]
        ring
    rw [key, Multiset.card_cons, pow_succ']
    refine Ideal.add_mem _ (Ideal.mul_mem_mul (hQ j) ih) ?_
    rw [← pow_succ', pow_succ]
    exact Ideal.mul_mem_mul hX (hDQ j)

/-- **Derivatives of monomials in a dual family** (W00, Lemma 8.16). Let `Q_j ∈ J` and let `D_i` be
derivations with `D_i Q_j ≡ δ_{ij} mod J`. Let `l = [i₁, …, i_s]` be a list of indices and `m` a
multiset of indices with `s ≤ |m|`. Then, modulo `J`, the product `D_{i₁} ⋯ D_{i_s}` maps `P Q^m`
to `m! P` if `l` and `m` have the same elements with the same multiplicities, and to `0`
otherwise. Here `Q^m = ∏_{j ∈ m} Q_j` and `m! = ∏_j (m_j)!`. -/
theorem list_prod_apply_mul_prod_map_sub_mem (D : ι → Derivation R A A) {J : Ideal A}
    {Q : ι → A} (hQ : ∀ j, Q j ∈ J) (hDQ : ∀ i j, D i (Q j) - (if i = j then 1 else 0) ∈ J)
    (P : A) (l : List ι) (m : Multiset ι) (hl : l.length ≤ Multiset.card m) :
    (l.map fun i ↦ (D i : Module.End R A)).prod (P * (m.map Q).prod) -
        (if (l : Multiset ι) = m then (∏ j ∈ m.toFinset, (m.count j).factorial) • P else 0) ∈
      J := by
  induction l using List.reverseRecOn generalizing m with
  | nil =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [ite_eq_right (by simpa [eq_comm] using hm), sub_zero]
      exact Ideal.pow_le_self (by simpa using hm)
        (Ideal.mul_mem_left _ P (prod_map_mem_pow hQ m))
  | append_singleton l i ih =>
    rw [List.length_append, List.length_singleton] at hl
    have hr := (D i).apply_mul_prod_map_sub_nsmul_mem_pow hQ (hDQ i) P m
    have hr' := list_prod_apply_mem_pow D l (n := 1)
      (Ideal.pow_le_pow_right (by omega) hr)
    rw [pow_one] at hr'
    -- split `D_i (P Q^m)` into its main part and a remainder in `J ^ |m|`
    have hsplit : (((l ++ [i]).map fun i ↦ (D i : Module.End R A)).prod (P * (m.map Q).prod)) =
        (l.map fun i ↦ (D i : Module.End R A)).prod
            (D i (P * (m.map Q).prod) - m.count i • (P * ((m.erase i).map Q).prod)) +
          m.count i • (l.map fun i ↦ (D i : Module.End R A)).prod
            (P * ((m.erase i).map Q).prod) := by
      rw [map_sub, map_nsmul, sub_add_cancel, List.map_append, List.prod_append]
      simp
    have hcoe : ((l ++ [i] : List ι) : Multiset ι) = i ::ₘ (l : Multiset ι) := by
      rw [← Multiset.coe_add, Multiset.coe_singleton, add_comm, Multiset.singleton_add]
    rw [hsplit, hcoe]
    by_cases him : i ∈ m
    · have hm := Multiset.cons_erase him
      have hfac := (m.prod_factorial_count_eq_count_mul_erase him).symm
      have hcard : l.length ≤ Multiset.card (m.erase i) := by
        have := Multiset.card_erase_add_one him
        omega
      have hite : m.count i • (if (l : Multiset ι) = m.erase i then
            (∏ j ∈ (m.erase i).toFinset, ((m.erase i).count j).factorial) • P else 0) =
          if i ::ₘ (l : Multiset ι) = m then
            (∏ j ∈ m.toFinset, (m.count j).factorial) • P else 0 := by
        by_cases hl' : (l : Multiset ι) = m.erase i
        · rw [ite_eq_left hl', ite_eq_left (by rw [hl', hm]), smul_smul, hfac]
        · rw [ite_eq_right hl', ite_eq_right fun h ↦ hl' (by rw [← h, Multiset.erase_cons_head]),
            smul_zero]
      rw [← hite, add_sub_assoc, ← smul_sub]
      exact Ideal.add_mem _ hr' (Submodule.smul_of_tower_mem _ _ (ih _ hcard))
    · simp only [Multiset.count_eq_zero.mpr him, zero_nsmul, sub_zero, add_zero] at hr' ⊢
      rwa [ite_eq_right fun h : i ::ₘ (l : Multiset ι) = m ↦ him (h ▸ Multiset.mem_cons_self i _),
        sub_zero]

/-- **Relations with constant coefficients on a monomial in a dual family.** Let `Q_j ∈ J` and let
`D_i` be derivations with `D_i Q_j ≡ δ_{ij} mod J`. If `c` is killed by every `D_i` and
`c Q^m = 0`, then `m! c ∈ c J`, where `m! = ∏_j (m_j)!`. -/
theorem exists_mem_nsmul_eq_mul_of_mul_prod_map_eq_zero (D : ι → Derivation R A A) {J : Ideal A}
    {Q : ι → A} (hQ : ∀ j, Q j ∈ J) (hDQ : ∀ i j, D i (Q j) - (if i = j then 1 else 0) ∈ J)
    {c : A} (hc : ∀ i, D i c = 0) {m : Multiset ι} (h : c * (m.map Q).prod = 0) :
    ∃ a ∈ J, (∏ j ∈ m.toFinset, (m.count j).factorial) • c = c * a := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  -- the operators are `c`-linear because every `D i` kills `c`
  have hlin (l : List ι) (x : A) : (l.map fun i ↦ (D i : Module.End R A)).prod (c * x) =
      c * (l.map fun i ↦ (D i : Module.End R A)).prod x := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih, hc]
  have key := list_prod_apply_mul_prod_map_sub_mem D hQ hDQ 1 l (l : Multiset ι) (by simp)
  rw [ite_eq_left rfl, one_mul] at key
  refine ⟨_, neg_mem key, ?_⟩
  have h0 := hlin l ((l : Multiset ι).map Q).prod
  have h' : c * ((l : Multiset ι).map Q).prod = 0 := h
  rw [h', map_zero] at h0
  rw [mul_neg, mul_sub, ← h0, zero_sub, neg_neg, mul_smul_comm, mul_one]
  rfl

variable {K : Type*} [Field K] [CharZero K] [Algebra K A]

/-- **Linear independence of monomials modulo an ideal of high vanishing order** (the claim in the
proof of W00, Theorem 8.18). Let `Q_j ∈ J` and let `D_i` be `K`-derivations with
`D_i Q_j ≡ δ_{ij} mod J`, over a field `K` of characteristic zero. Suppose every product of at most
`S₀` of the derivations `D_i` maps the ideal `I` into `J`, and let `E` be a subspace of `A` meeting
`J` only in `0`. If `∑_{m ∈ 𝒜} P_m Q^m ∈ I` with `P_m ∈ E` for a finite set `𝒜` of multisets of
size at most `S₀`, then every `P_m` vanishes. -/
theorem eq_zero_of_sum_mul_prod_map_mem (D : ι → Derivation K A A) {I J : Ideal A} {Q : ι → A}
    (hQ : ∀ j, Q j ∈ J) (hDQ : ∀ i j, D i (Q j) - (if i = j then 1 else 0) ∈ J) {S₀ : ℕ}
    (hI : ∀ l : List ι, l.length ≤ S₀ → ∀ x ∈ I,
      (l.map fun i ↦ (D i : Module.End K A)).prod x ∈ J)
    {E : Submodule K A} (hE : Disjoint E (J.restrictScalars K)) {𝒜 : Finset (Multiset ι)}
    (h𝒜 : ∀ m ∈ 𝒜, Multiset.card m ≤ S₀) {P : Multiset ι → A} (hP : ∀ m ∈ 𝒜, P m ∈ E)
    (hsum : ∑ m ∈ 𝒜, P m * (m.map Q).prod ∈ I) : ∀ m ∈ 𝒜, P m = 0 := by
  classical
  by_contra! h
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image (𝒜.filter fun m ↦ P m ≠ 0)
    Multiset.card (by simpa [Finset.filter_nonempty_iff] using h)
  rw [Finset.mem_filter] at hm₀
  set l := m₀.toList
  set c := ∏ j ∈ m₀.toFinset, (m₀.count j).factorial
  -- applying the derivations of `m₀` to the relation leaves `m₀! P_{m₀}` modulo `J`
  have hJ : c • P m₀ ∈ J := by
    have h₁ := hI l (by simpa [l] using h𝒜 m₀ hm₀.1) _ hsum
    have h₂ : ∑ m ∈ 𝒜, ((l.map fun i ↦ (D i : Module.End K A)).prod (P m * (m.map Q).prod) -
        if (l : Multiset ι) = m then (∏ j ∈ m.toFinset, (m.count j).factorial) • P m else 0) ∈
          J := by
      refine J.sum_mem fun m hm ↦ ?_
      by_cases hPm : P m = 0
      · simp [hPm]
      · exact list_prod_apply_mul_prod_map_sub_mem D hQ hDQ (P m) l m
          (by simpa [l] using hmin m (Finset.mem_filter.mpr ⟨hm, hPm⟩))
    rw [Finset.sum_sub_distrib, ← map_sum, Multiset.coe_toList, Finset.sum_ite_eq,
      ite_eq_left hm₀.1] at h₂
    have h₃ := J.sub_mem h₁ h₂
    rwa [sub_sub_cancel] at h₃
  have hc : c • P m₀ = 0 :=
    (Submodule.disjoint_def.mp hE) _ (Submodule.smul_of_tower_mem _ c (hP m₀ hm₀.1)) hJ
  rw [← Nat.cast_smul_eq_nsmul K, smul_eq_zero, Nat.cast_eq_zero] at hc
  exact hm₀.2 (hc.resolve_left (by
    simpa [Finsupp.prod] using Finsupp.prod_factorial_ne_zero (R := ℕ) (Multiset.toFinsupp m₀)))

/-- **Wüstholz's dimension count** (inequality (8.20) in the proof of W00, Theorem 8.18). Let
`Q_j ∈ J` and let `D_i` be `K`-derivations with `D_i Q_j ≡ δ_{ij} mod J`, over a field `K` of
characteristic zero. Suppose every product of at most `S₀` of the derivations `D_i` maps the ideal
`I` into `J`, and let `E` be a subspace of `A` meeting `J` only in `0`. If a subspace `F` contains
`P Q^m` for every `P ∈ E` and every multiset `m` in a finite set `𝒜` of multisets of size at most
`S₀`, and the image of `F` in `A ⧸ I` is finite-dimensional, then
`#𝒜 · dim E ≤ dim (F + I) / I`. -/
theorem card_mul_finrank_le_finrank_map (D : ι → Derivation K A A) {I J : Ideal A} {Q : ι → A}
    (hQ : ∀ j, Q j ∈ J) (hDQ : ∀ i j, D i (Q j) - (if i = j then 1 else 0) ∈ J) {S₀ : ℕ}
    (hI : ∀ l : List ι, l.length ≤ S₀ → ∀ x ∈ I,
      (l.map fun i ↦ (D i : Module.End K A)).prod x ∈ J)
    {E : Submodule K A} (hE : Disjoint E (J.restrictScalars K)) {𝒜 : Finset (Multiset ι)}
    (h𝒜 : ∀ m ∈ 𝒜, Multiset.card m ≤ S₀) {F : Submodule K A}
    (hF : ∀ m ∈ 𝒜, ∀ P ∈ E, P * (m.map Q).prod ∈ F)
    [FiniteDimensional K (F.map (Ideal.Quotient.mkₐ K I).toLinearMap)] :
    𝒜.card * finrank K E ≤ finrank K (F.map (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  -- the map `(P_m)_{m ∈ 𝒜} ↦ ∑ P_m Q^m mod I` from `E^𝒜` is injective
  let Φ : (𝒜 → E) →ₗ[K] A ⧸ I := ∑ m : 𝒜, (Ideal.Quotient.mkₐ K I).toLinearMap ∘ₗ
    LinearMap.mulRight K ((m : Multiset ι).map Q).prod ∘ₗ E.subtype ∘ₗ LinearMap.proj m
  have hΦ (f : 𝒜 → E) :
      Φ f = Ideal.Quotient.mk I (∑ m : 𝒜, (f m : A) * ((m : Multiset ι).map Q).prod) := by
    simp [Φ, map_sum]
  have hrange : LinearMap.range Φ ≤ F.map (Ideal.Quotient.mkₐ K I).toLinearMap := by
    rintro _ ⟨f, rfl⟩
    rw [hΦ]
    exact ⟨_, F.sum_mem fun m _ ↦ hF _ (Subtype.prop m) _ (f m).prop, rfl⟩
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker, hΦ, Ideal.Quotient.eq_zero_iff_mem] at hf
    classical
    have h0 := eq_zero_of_sum_mul_prod_map_mem D hQ hDQ hI hE h𝒜
      (P := fun m ↦ if h : m ∈ 𝒜 then (f ⟨m, h⟩ : A) else 0)
      (fun m hm ↦ by simp [hm]) (by
        rw [← Finset.sum_coe_sort 𝒜]
        simpa using hf)
    funext m
    simpa [m.property] using h0 m m.property
  by_cases hfin : FiniteDimensional K E
  · have := LinearMap.finrank_range_of_inj hinj
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul] at this
    exact this ▸ Submodule.finrank_mono hrange
  · rw [Module.finrank_of_not_finite hfin, mul_zero]
    exact Nat.zero_le _

end Derivation
