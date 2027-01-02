/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.ConstantTerm.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.LinearAlgebra.Basis.OfTriangular
import TauCeti.LinearAlgebra.Finsupp.Supported
import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandPair

/-!
# Triangularity of constant terms

Let `K` and `H` be subgroups of a group `G`, and let `t : Λ → G` be a family of elements, for
instance the values of the cocharacters of a torus at a uniformizer. This file isolates the
conditions on the double cosets `K t(b) K` under which the matrix from the values of a Hecke
function of level `K` to its constant terms along `H` is unitriangular
(`Subgroup.IsTriangularFamily`), and draws the conclusions:

* the constant term at `t a` only involves values at `t b` for `b` above `a`, and for `a` in the
  chosen set `S` of representatives of the double cosets the coefficient of the value at `t a` is
  `1`;
* the constant terms at the elements `t a`, for `a ∈ S`, determine the Hecke function, over any
  coefficients with cancellative addition;
* over a commutative ring they identify the module of Hecke functions with the finitely supported
  functions on `S`, if each element of `S` has only finitely many elements of `S` below it and the
  double cosets are finite unions of cosets.

This is the part of Satake's argument that does not depend on the group. It generalizes the
triangularity on `GL_n` of `TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Triangular`, where `H`
is the group of upper unitriangular matrices, `t` gives the diagonal matrices of powers of a
uniformizer, and the relation is majorization of exponents.

## Main definitions

* `Subgroup.IsTriangularFamily`: the conditions on `K`, `H` and the family `t`.
* `Subgroup.IsTriangularFamily.constantTermEquiv`: the linear equivalence of the third item.

## Main results

* `Subgroup.IsTriangularFamily.exists_mem_of_constantTerm_ne_zero`,
  `Subgroup.IsTriangularFamily.constantTerm_add_apply_eq`: triangularity, and the coefficient `1`.
* `Subgroup.IsTriangularFamily.finite_support_constantTerm`: finiteness of the support on `S`, if
  each element of `S` has only finitely many elements of `S` below it.
* `Subgroup.IsTriangularFamily.eq_of_constantTerm_eq`: injectivity, if addition in the coefficients
  is cancellative.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* P. Cartier, *Representations of `p`-adic groups: a survey*, Proc. Sympos. Pure Math. 33 (1979),
  part 1, §4.2, for the triangularity argument.
-/

public section

open DoubleCoset TauCeti Subgroup.HeckeFunctionAlgebra
open scoped Pointwise

namespace Subgroup

variable {G A Λ : Type*} [Group G]

/-- A family `t : Λ → G` is *triangular* for the subgroups `K` and `H`, a relation `r` on `Λ` and a
set `S ⊆ Λ` if the elements `t b` with `b ∈ S` represent all double cosets of `K`, the relation `r`
is transitive and antisymmetric on `S`, and

* if `t a * H` meets `K * t b * K`, with `b ∈ S`, then `r a b`;
* `t a * H` meets `K * t a * K` only in `t a * (H ∩ K)`, for `a ∈ S`. -/
structure IsTriangularFamily (K H : Subgroup G) (r : Λ → Λ → Prop) (S : Set Λ) (t : Λ → G) :
    Prop where
  /-- The elements `t b` with `b ∈ S` represent all double cosets. -/
  exists_mem_doubleCoset (g : G) : ∃ b ∈ S, g ∈ doubleCoset (t b) K K
  /-- If `t a * H` meets the double coset of `t b`, with `b ∈ S`, then `a` is below `b`. -/
  rel_of_mem_doubleCoset {a b : Λ} (hb : b ∈ S) {u : G} (hu : u ∈ H)
    (h : t a * u ∈ doubleCoset (t b) K K) : r a b
  /-- For `a ∈ S`, the translate `t a * H` meets the double coset of `t a` only in the trivial coset
  `t a * (H ∩ K)`. -/
  mem_of_mem_doubleCoset {a : Λ} (ha : a ∈ S) {u : G} (hu : u ∈ H)
    (h : t a * u ∈ doubleCoset (t a) K K) : u ∈ K
  /-- The relation is transitive on `S`. -/
  trans {a b c : Λ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : r a b) (hbc : r b c) : r a c
  /-- The relation is antisymmetric on `S`. -/
  antisymm {a b : Λ} (ha : a ∈ S) (hb : b ∈ S) (hab : r a b) (hba : r b a) : a = b

namespace IsTriangularFamily

variable {K H : Subgroup G} {r : Λ → Λ → Prop} {S : Set Λ} {t : Λ → G}

/-- The relation of a triangular family holds between `a` and an element `b` of `S` as soon as `t a`
lies in the double coset of `t b`. -/
theorem rel_of_apply_mem_doubleCoset (h : IsTriangularFamily K H r S t) {a b : Λ} (hb : b ∈ S)
    (hab : t a ∈ doubleCoset (t b) K K) : r a b :=
  h.rel_of_mem_doubleCoset hb H.one_mem (by rwa [mul_one])

/-- The relation of a triangular family is reflexive on `S`. -/
theorem refl (h : IsTriangularFamily K H r S t) {a : Λ} (ha : a ∈ S) : r a a :=
  h.rel_of_apply_mem_doubleCoset ha (mem_doubleCoset_self K K _)

/-- Distinct elements of `S` represent distinct double cosets. -/
theorem eq_of_mem_doubleCoset (h : IsTriangularFamily K H r S t) {a b : Λ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : t a ∈ doubleCoset (t b) K K) : a = b :=
  h.antisymm ha hb (h.rel_of_apply_mem_doubleCoset hb hab)
    (h.rel_of_apply_mem_doubleCoset ha (doubleCoset_eq_of_mem hab ▸ mem_doubleCoset_self K K _))

section Semiring

variable [CommSemiring A]

/-- If the constant term of `f` at `t a` is nonzero, then `f` is nonzero at `t b` for some `b ∈ S`
above `a`. -/
theorem exists_mem_of_constantTerm_ne_zero (h : IsTriangularFamily K H r S t)
    {f : K.HeckeFunctionAlgebra A} {a : Λ} (ha : constantTerm H f (t a) ≠ 0) :
    ∃ b ∈ S, r a b ∧ f (t b) ≠ 0 := by
  obtain ⟨u, hu, hne⟩ := exists_apply_mul_ne_zero_of_constantTerm_ne_zero H ha
  obtain ⟨b, hb, hmem⟩ := h.exists_mem_doubleCoset (t a * u)
  exact ⟨b, hb, h.rel_of_mem_doubleCoset hb hu hmem,
    f.isHeckeFunction.biInvariant.eq_of_mem_doubleCoset hmem ▸ hne⟩

/-- **Unitriangularity.** If two Hecke functions agree at `t b` for every `b ≠ a` in `S` above `a`,
then their constant terms at `t a` differ by exactly as much as their values at `t a`. The statement
is additive, to make sense over a semiring. -/
theorem constantTerm_add_apply_eq (h : IsTriangularFamily K H r S t)
    {f f' : K.HeckeFunctionAlgebra A} {a : Λ}
    (hf : ∀ b ∈ S, r a b → b ≠ a → f (t b) = f' (t b)) :
    constantTerm H f (t a) + f' (t a) = constantTerm H f' (t a) + f (t a) := by
  -- Split off the trivial coset, whose term is the value at `t a`.
  have hone (F : K.HeckeFunctionAlgebra A) : constantTerm H F (t a) = F (t a) +
      ∑ᶠ (u : H ⧸ K.subgroupOf H) (_ : u ≠ QuotientGroup.mk 1), F (t a * (u.out : G)) := by
    rw [constantTerm_apply, ← add_finsum_cond_ne (QuotientGroup.mk 1)
      (F.finite_support_apply_mul_out H (t a))]
    simp
  -- On the other cosets `f` and `f'` agree.
  have hne (u : H ⧸ K.subgroupOf H) (hu : u ≠ QuotientGroup.mk 1) :
      f (t a * (u.out : G)) = f' (t a * (u.out : G)) := by
    obtain ⟨b, hb, hmem⟩ := h.exists_mem_doubleCoset (t a * (u.out : G))
    rw [f.isHeckeFunction.biInvariant.eq_of_mem_doubleCoset hmem,
      f'.isHeckeFunction.biInvariant.eq_of_mem_doubleCoset hmem]
    refine hf b hb (h.rel_of_mem_doubleCoset hb u.out.property hmem) ?_
    rintro rfl
    exact hu (QuotientGroup.out_mem_iff.1
      (mem_subgroupOf.2 (h.mem_of_mem_doubleCoset hb u.out.property hmem)))
  rw [hone f, hone f', finsum_congr fun u ↦ finsum_congr (hne u)]
  ac_rfl

/-- If `f` vanishes at `t b` for every `b ≠ a` in `S` above `a`, then the constant term of `f` at
`t a` is `f (t a)`. -/
theorem constantTerm_eq_apply (h : IsTriangularFamily K H r S t) {f : K.HeckeFunctionAlgebra A}
    {a : Λ} (hf : ∀ b ∈ S, r a b → b ≠ a → f (t b) = 0) :
    constantTerm H f (t a) = f (t a) := by
  have key := h.constantTerm_add_apply_eq (f' := 0) fun b hb hab hba ↦ by
    rw [hf b hb hab hba, zero_apply]
  rwa [zero_apply, add_zero, map_zero, Pi.zero_apply, zero_add] at key

/-- A Hecke function is nonzero at `t a` for only finitely many `a ∈ S`. -/
theorem finite_setOf_apply_ne_zero (h : IsTriangularFamily K H r S t)
    (f : K.HeckeFunctionAlgebra A) : {a ∈ S | f (t a) ≠ 0}.Finite := by
  -- These values are the constant terms along the trivial subgroup.
  have key := finite_support_constantTerm_comp ⊥ (t := fun a : S ↦ t a) (fun a b u u' hu hu' hab ↦
    Subtype.ext (h.eq_of_mem_doubleCoset a.property b.property (mem_doubleCoset.mpr
      ⟨1, K.one_mem, _, K.inv_mem hab, by rw [mem_bot.mp hu, mem_bot.mp hu']; group⟩))) f
  simp only [constantTerm_bot] at key
  exact (key.image Subtype.val).subset fun a ha ↦ ⟨⟨a, ha.1⟩, ha.2, rfl⟩

/-- If every element of `S` has only finitely many elements of `S` below it, then only finitely many
of the constant terms of a Hecke function at the elements `t a` with `a ∈ S` are nonzero. -/
theorem finite_support_constantTerm (h : IsTriangularFamily K H r S t)
    (hfin : ∀ b ∈ S, {a ∈ S | r a b}.Finite) (f : K.HeckeFunctionAlgebra A) :
    (Function.support fun a : S ↦ constantTerm H f (t a)).Finite :=
  (((h.finite_setOf_apply_ne_zero f).biUnion fun b hb ↦ hfin b hb.1).preimage
    Subtype.val_injective.injOn).subset fun a ha ↦ by
      obtain ⟨b, hb, hab, hne⟩ := h.exists_mem_of_constantTerm_ne_zero ha
      exact Set.mem_biUnion (show b ∈ {a ∈ S | f (t a) ≠ 0} from ⟨hb, hne⟩) ⟨a.property, hab⟩

/-- **Injectivity.** If addition in the coefficient semiring is cancellative, a Hecke function is
determined by its constant terms at the elements `t a` with `a ∈ S`. -/
theorem eq_of_constantTerm_eq [IsCancelAdd A] (h : IsTriangularFamily K H r S t)
    {f f' : K.HeckeFunctionAlgebra A}
    (hf : ∀ a ∈ S, constantTerm H f (t a) = constantTerm H f' (t a)) : f = f' := by
  -- It suffices to compare the values at the representatives of the double cosets.
  suffices hS : ∀ a ∈ S, f (t a) = f' (t a) by
    refine HeckeFunctionAlgebra.ext fun g ↦ ?_
    obtain ⟨b, hb, hmem⟩ := h.exists_mem_doubleCoset g
    rw [f.isHeckeFunction.biInvariant.eq_of_mem_doubleCoset hmem,
      f'.isHeckeFunction.biInvariant.eq_of_mem_doubleCoset hmem, hS b hb]
  by_contra! hne
  obtain ⟨a₀, ha₀, hne⟩ := hne
  let : PartialOrder S :=
    { le a b := r a b
      le_refl a := h.refl a.property
      le_trans a b c := h.trans a.property b.property c.property
      le_antisymm a b hab hba := Subtype.ext (h.antisymm a.property b.property hab hba) }
  -- Among the elements where `f` and `f'` differ, take a maximal one.
  have hfin : {a : S | f (t a) ≠ f' (t a)}.Finite :=
    (((h.finite_setOf_apply_ne_zero f).union (h.finite_setOf_apply_ne_zero f')).preimage
      Subtype.val_injective.injOn).subset fun a hfa ↦ or_iff_not_imp_left.2 fun h0 ↦
        ⟨a.property, fun h0' ↦ hfa ((not_not.1 fun hn ↦ h0 ⟨a.property, hn⟩).trans h0'.symm)⟩
  obtain ⟨a, hfa, hmax⟩ := hfin.exists_maximal ⟨⟨a₀, ha₀⟩, hne⟩
  have key := h.constantTerm_add_apply_eq (f := f) (f' := f') fun b hb hab hba ↦ by
    by_contra hfb
    exact hba (h.antisymm hb a.property (hmax (y := ⟨b, hb⟩) hfb hab) hab)
  rw [hf a a.property] at key
  exact hfa (add_left_cancel key).symm

section Indicator

variable {b : Λ} [(ConjAct.toConjAct (t b) • K).IsFiniteRelIndex K]

/-- For `b ∈ S`, the constant term of the indicator function of `K * t b * K` at `t b` is `1`. -/
theorem constantTerm_indicatorDoubleCoset_self (h : IsTriangularFamily K H r S t) (hb : b ∈ S) :
    constantTerm H (indicatorDoubleCoset K A (t b)) (t b) = 1 := by
  rw [h.constantTerm_eq_apply fun c hc _ hcb ↦ by_contra fun hne ↦
    hcb (h.eq_of_mem_doubleCoset hc hb (support_indicatorDoubleCoset_subset K A _ hne)),
    coe_indicatorDoubleCoset, Set.indicator_of_mem (mem_doubleCoset_self _ _ _), Pi.one_apply]

/-- For `b ∈ S`, the constant term of the indicator function of `K * t b * K` at `t a` vanishes
unless `a` is below `b`. -/
theorem rel_of_constantTerm_indicatorDoubleCoset_ne_zero (h : IsTriangularFamily K H r S t)
    (hb : b ∈ S) {a : Λ} (ha : constantTerm H (indicatorDoubleCoset K A (t b)) (t a) ≠ 0) :
    r a b := by
  obtain ⟨c, hc, hac, hne⟩ := h.exists_mem_of_constantTerm_ne_zero ha
  rwa [← h.eq_of_mem_doubleCoset hc hb (support_indicatorDoubleCoset_subset K A _ hne)]

end Indicator

end Semiring

section Ring

variable [CommRing A]

/-- The constant terms at the elements of `S`, as a finitely supported function. -/
private noncomputable def constantTermFinsupp (h : IsTriangularFamily K H r S t)
    (hfin : ∀ b ∈ S, {a ∈ S | r a b}.Finite) : K.HeckeFunctionAlgebra A →ₗ[A] S →₀ A where
  toFun f := Finsupp.ofSupportFinite (fun a ↦ constantTerm H f (t a))
    (h.finite_support_constantTerm hfin f)
  map_add' f f' := by ext a; simp [Finsupp.ofSupportFinite_coe]
  map_smul' c f := by ext a; simp [Finsupp.ofSupportFinite_coe]

private theorem constantTermFinsupp_apply (h : IsTriangularFamily K H r S t)
    (hfin : ∀ b ∈ S, {a ∈ S | r a b}.Finite) (f : K.HeckeFunctionAlgebra A) (a : S) :
    h.constantTermFinsupp hfin f a = constantTerm H f (t a) :=
  congrFun Finsupp.ofSupportFinite_coe a

private theorem constantTermFinsupp_bijective (h : IsTriangularFamily K H r S t)
    (hfin : ∀ b ∈ S, {a ∈ S | r a b}.Finite)
    (hK : ∀ b ∈ S, (ConjAct.toConjAct (t b) • K).IsFiniteRelIndex K) :
    Function.Bijective (h.constantTermFinsupp (A := A) hfin) := by
  refine ⟨fun f f' hff' ↦ h.eq_of_constantTerm_eq fun a ha ↦ ?_, LinearMap.range_eq_top.1 ?_⟩
  · simpa only [constantTermFinsupp_apply] using DFunLike.congr_fun hff' ⟨a, ha⟩
  -- The indicator of the double coset of `t b` has constant term `1` at `t b`. Its other nonzero
  -- constant terms are at elements with fewer elements below them than `b`.
  have (b : S) := hK b b.property
  let v (b : S) := h.constantTermFinsupp hfin (indicatorDoubleCoset K A (t b))
  refine Finsupp.basisSingleOne.eq_top_of_mem_of_sub_smul_mem_span_image_apply_lt
    (fun b : S ↦ {a ∈ S | r a b}.ncard) (v := v) (u := 1)
    (fun _ ↦ isUnit_one) (fun b ↦ ?_) fun b ↦ LinearMap.mem_range_self _ _
  have hvb : v b b = 1 := (h.constantTermFinsupp_apply hfin _ b).trans
    (h.constantTerm_indicatorDoubleCoset_self b.property)
  rw [Finsupp.coe_basisSingleOne, ← Finsupp.supported_eq_span_single, Pi.one_apply, one_smul,
    ← hvb]
  refine Finsupp.sub_single_mem_supported A (v b) b fun a ha ↦ or_iff_not_imp_right.2 fun hab ↦ ?_
  rw [Finsupp.mem_support_iff, constantTermFinsupp_apply] at ha
  have hr := h.rel_of_constantTerm_indicatorDoubleCoset_ne_zero b.property ha
  exact Set.ncard_lt_ncard ⟨fun c hc ↦ ⟨hc.1, h.trans hc.1 a.property b.property hc.2 hr⟩,
    fun hsub ↦ hab (Subtype.ext (h.antisymm a.property b.property hr
      (hsub ⟨b.property, h.refl b.property⟩).2))⟩ (hfin b b.property)

/-- **Hecke functions and finitely supported functions on representatives.** Suppose that every
element of `S` has only finitely many elements of `S` below it, and that the double cosets of the
elements `t b` with `b ∈ S` are finite unions of left cosets. Over any commutative ring `A`, sending
a Hecke function to its constant terms at the elements `t a` with `a ∈ S` is an `A`-linear
equivalence onto the finitely supported functions on `S`. -/
noncomputable def constantTermEquiv (h : IsTriangularFamily K H r S t)
    (hfin : ∀ b ∈ S, {a ∈ S | r a b}.Finite)
    (hK : ∀ b ∈ S, (ConjAct.toConjAct (t b) • K).IsFiniteRelIndex K) :
    K.HeckeFunctionAlgebra A ≃ₗ[A] (S →₀ A) :=
  LinearEquiv.ofBijective (h.constantTermFinsupp hfin) (h.constantTermFinsupp_bijective hfin hK)

/-- The value of `constantTermEquiv` at `a` is the constant term at `t a`. -/
@[simp]
theorem constantTermEquiv_apply (h : IsTriangularFamily K H r S t)
    (hfin : ∀ b ∈ S, {a ∈ S | r a b}.Finite)
    (hK : ∀ b ∈ S, (ConjAct.toConjAct (t b) • K).IsFiniteRelIndex K)
    (f : K.HeckeFunctionAlgebra A) (a : S) :
    h.constantTermEquiv hfin hK f a = constantTerm H f (t a) := by
  rw [constantTermEquiv, LinearEquiv.ofBijective_apply, constantTermFinsupp_apply]

end Ring

end IsTriangularFamily

end Subgroup
