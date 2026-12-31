/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EntriesAndInv
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Common denominators of adelic vectors and matrices

A compact set of matrices in `GL_n(𝔸_f)` has a common denominator: one nonzero element of `R`
clears the denominators of all entries of these matrices and of their inverses. For the matrices
of `GL_n(K)` in the set this bounds the denominators of the entries in the usual sense.

Multiplication by an integral non-zero-divisor `β`, followed by reduction modulo `(β)`,
identifies the classes of a subgroup of bounded-denominator vectors modulo integrality
with a subgroup of the product of the residue rings. This gives divisibility, not just
an upper bound, for the number of classes. The classes can index a sum of translates
of an integral lattice vacuum.

## Main declarations

* `IsDedekindDomain.FiniteAdeleRing.exists_forall_entriesAndInv_mul_mem_integralAdeles`,
  `IsDedekindDomain.FiniteAdeleRing.exists_forall_entriesAndInv_mul_mem_range`: the common
  denominator of a compact set of invertible matrices, over the finite adeles and for the rational
  matrices in the set.
* `IsDedekindDomain.FiniteAdeleRing.exists_forall_den_dvd_of_isCompact`: over `ℚ`, the
  denominators `Matrix.den` of these matrices and of their inverses divide one positive integer.
* `IsDedekindDomain.FiniteAdeleRing.relIndex_piIntegralAdeles_dvd_card`,
  `IsDedekindDomain.FiniteAdeleRing.exists_finset_sub_mem_piIntegralAdeles`: the number of classes
  of vectors with a common denominator modulo integral vectors.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), Lemma 4.3, p. 17 (denominators of matrices).
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- With common integral denominator `β`, the relative index of integral vectors in `L`
divides the cardinality of the `ι`-fold product of `Ô/(β)`. -/
theorem relIndex_piIntegralAdeles_dvd_card (L : AddSubgroup (ι → 𝔸ᶠ[R, K]))
    (β : integralAdeles R K) (hβ : IsLeftRegular (β : 𝔸ᶠ[R, K]))
    (hL : ∀ x ∈ L, ∀ i, (β : 𝔸ᶠ[R, K]) * x i ∈ integralAdeles R K) :
    (piIntegralAdeles R K ι).relIndex L ∣ Nat.card (ι → integralAdeles R K ⧸ Ideal.span {β}) := by
  let f : L →+ (ι → integralAdeles R K ⧸ Ideal.span {β}) := AddMonoidHom.pi fun i ↦
    (Ideal.Quotient.mk _).toAddMonoidHom.comp
      { toFun := fun x ↦ ⟨(β : 𝔸ᶠ[R, K]) * x.val i, hL _ x.property i⟩
        map_zero' := Subtype.ext (mul_zero _)
        map_add' := fun x y ↦ Subtype.ext (mul_add _ (x.val i) (y.val i)) }
  have hf : f.ker = (piIntegralAdeles R K ι).addSubgroupOf L := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_piIntegralAdeles]
    rw [funext_iff]
    apply forall_congr' fun i ↦ ?_
    have he : f x i = Ideal.Quotient.mk _ ⟨(β : 𝔸ᶠ[R, K]) * x.val i, hL _ x.property i⟩ := rfl
    rw [he, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, ha⟩
      have he := congrArg Subtype.val ha
      rw [MulMemClass.coe_mul, mul_comm] at he
      exact (hβ he) ▸ a.property
    · intro hi
      exact ⟨⟨x.val i, hi⟩, Subtype.ext (mul_comm _ _)⟩
  rw [AddSubgroup.relIndex, ← hf, AddSubgroup.index_ker]
  exact AddSubgroup.card_addSubgroup_dvd_card f.range

/-- Choose one representative in `L` for every class modulo integral vectors. With a common
integral denominator `β`, the number chosen divides the number of residue vectors modulo `β`. -/
theorem exists_finset_sub_mem_piIntegralAdeles [Ring.HasFiniteQuotients R] [Finite ι]
    (L : AddSubgroup (ι → 𝔸ᶠ[R, K])) (β : integralAdeles R K)
    (hβ : IsUnit (β : 𝔸ᶠ[R, K]))
    (hL : ∀ x ∈ L, ∀ i, (β : 𝔸ᶠ[R, K]) * x i ∈ integralAdeles R K) :
    ∃ t : Finset L, t.card ∣ Nat.card (ι → integralAdeles R K ⧸ Ideal.span {β}) ∧
      ∀ x : L, ∃! y, y ∈ t ∧ x.val - y.val ∈ piIntegralAdeles R K ι := by
  classical
  let P := piIntegralAdeles R K ι
  let H := P.addSubgroupOf L
  let _ := finite_quotient_span_singleton_of_isUnit β hβ
  have hdvd : H.index ∣ _ := relIndex_piIntegralAdeles_dvd_card L β hβ.isRegular.left hL
  have hfin : H.index ≠ 0 := fun h ↦ Nat.card_pos.ne' (Nat.zero_dvd.mp (h ▸ hdvd))
  let _ : Finite (L ⧸ H) := Nat.finite_of_card_ne_zero hfin
  let _ := Fintype.ofFinite (L ⧸ H)
  let e : (L ⧸ H) ↪ L := ⟨Quotient.out, Quotient.out_injective⟩
  refine ⟨Finset.univ.map e, ?_, ?_⟩
  · rwa [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
  · intro x
    have he (q : L ⧸ H) : ((e q : L) : L ⧸ H) = q := QuotientAddGroup.out_eq' q
    have hm (y : L) : x.val - y.val ∈ P ↔ (y : L ⧸ H) = x := by
      rw [QuotientAddGroup.eq, ← sub_eq_neg_add]
      rfl
    refine ⟨e (x : L ⧸ H), ⟨Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩, (hm _).2 (he _)⟩, ?_⟩
    rintro y ⟨hy, hxy⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hy
    exact congrArg e ((he q).symm.trans ((hm _).1 hxy))

section GeneralLinearGroup

variable [Fintype ι] [DecidableEq ι]

/-- **A compact set of invertible matrices over the finite adeles has a common denominator**: some
non-zero-divisor `d` in `R` makes all entries of `d g` and `d g⁻¹` integral, for every `g` in the
set. -/
theorem exists_forall_entriesAndInv_mul_mem_integralAdeles {C : Set (GL ι 𝔸ᶠ[R, K])}
    (hC : IsCompact C) :
    ∃ d ∈ nonZeroDivisors R, ∀ g ∈ C, ∀ s,
      g.entriesAndInv s * algebraMap R 𝔸ᶠ[R, K] d ∈ integralAdeles R K := by
  obtain ⟨d, hd, h⟩ := mul_nonZeroDivisor_mem_integralAdeles_of_isCompact (isCompact_iUnion fun s ↦
    hC.image ((continuous_apply s).comp Matrix.GeneralLinearGroup.continuous_entriesAndInv))
  exact ⟨d, hd, fun g hg s ↦ h _ (Set.mem_iUnion.2 ⟨s, g, hg, rfl⟩)⟩

/-- **The rational matrices in a compact set have bounded denominators**: for a compact set `C` in
`GL_n(𝔸_f)`, some non-zero-divisor `d` in `R` makes all entries of `d γ` and `d γ⁻¹` elements of
`R`, for every `γ` in `GL_n(K)` that lies in `C`. -/
theorem exists_forall_entriesAndInv_mul_mem_range {C : Set (GL ι 𝔸ᶠ[R, K])} (hC : IsCompact C) :
    ∃ d ∈ nonZeroDivisors R, ∀ γ : GL ι K,
      Matrix.GeneralLinearGroup.map (algebraMap K 𝔸ᶠ[R, K]) γ ∈ C → ∀ s,
        γ.entriesAndInv s * algebraMap R K d ∈ (algebraMap R K).range := by
  obtain ⟨d, hd, h⟩ := exists_forall_entriesAndInv_mul_mem_integralAdeles hC
  refine ⟨d, hd, fun γ hγ s ↦ ?_⟩
  rw [← algebraMap_mem_integralAdeles_iff, map_mul, ← IsScalarTower.algebraMap_apply]
  simpa only [Matrix.GeneralLinearGroup.entriesAndInv_map, Function.comp_apply] using h _ hγ s

/-- **Bounded denominators over `ℚ`**: for a compact set `C` in `GL_n(𝔸_f)`, the denominators of `γ`
and `γ⁻¹`, for `γ` in `GL_n(ℚ)` that lies in `C`, all divide one positive integer. -/
theorem exists_forall_den_dvd_of_isCompact {C : Set (GL ι 𝔸ᶠ[ℤ, ℚ])} (hC : IsCompact C) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ γ : GL ι ℚ,
      Matrix.GeneralLinearGroup.map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]) γ ∈ C →
        (γ : Matrix ι ι ℚ).den ∣ d ∧ (↑γ⁻¹ : Matrix ι ι ℚ).den ∣ d := by
  obtain ⟨d, hd, h⟩ := exists_forall_entriesAndInv_mul_mem_range hC
  refine ⟨d.natAbs, Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero hd), fun γ hγ ↦ ?_⟩
  have hdvd (s) : (γ.entriesAndInv s).den ∣ d.natAbs := by
    obtain ⟨z, hz⟩ := h γ hγ s
    exact Int.natCast_dvd.1 ((Rat.den_dvd_iff_exists_mul_intCast_eq _ _).2 ⟨z, hz.symm⟩)
  simpa only [Sum.forall, Prod.forall, Matrix.GeneralLinearGroup.entriesAndInv_inl,
    Matrix.GeneralLinearGroup.entriesAndInv_inr, ← Matrix.den_dvd_iff] using hdvd

end GeneralLinearGroup

end IsDedekindDomain.FiniteAdeleRing
