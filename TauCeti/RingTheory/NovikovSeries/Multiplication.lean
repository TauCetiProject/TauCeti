/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.BigOperators

/-!
# Convolution of Novikov series

Let `H` be an additive monoid with a period homomorphism `N : H →+ ℝ`. The product of two
Novikov series `a` and `b` is their convolution
`(a * b).coeff h = ∑ a.coeff u * b.coeff v`, the sum running over the pairs `(u, v)` with
`u + v = h` and both coefficients nonzero. There are only finitely many such pairs
(`NovikovSeries.finite_setOf_add_eq`), because the periods of each support are bounded below and
only finitely many exponents of a series lie below any period cutoff. With this product the
Novikov series form a ring, the Novikov completion of the group ring `R[H]` along the period
filtration: it is the coefficient ring of the Novikov complex of a closed one-form and of capped
Hamiltonian Floer complexes.

All ring laws are proved by finite-support arguments. The basic tool is
`NovikovSeries.coeff_mul_eq_sum`: a coefficient of a product may be computed as a sum over any
finite set of pairs adding up to the exponent which contains every pair of support exponents.
Associativity is proved once for convolutions along any compatible biadditive coefficient maps
(`NovikovSeries.convolution_assoc`), and rests on the uniform cutoff lemma
`NovikovSeries.finite_setOf_period_add_add_lt` for triples of support exponents, from
`TauCeti.RingTheory.NovikovSeries.Basic`. The same statement gives the module laws of Novikov
series acting on vector-valued Novikov series, in `TauCeti.RingTheory.NovikovSeries.BaseChange`.

The arrangement of the instances follows Mathlib's `HahnSeries` in
`Mathlib/RingTheory/HahnSeries/Multiplication.lean`; the support arguments are different, since
`H` carries no order here.

## Main definitions

* `TauCeti.NovikovSeries.convolution`: the convolution of Novikov series along an additive
  bilinear map of their coefficients. Its `R`-bilinear version along an `R`-bilinear map is
  `TauCeti.NovikovSeries.convolutionₗ`, in `TauCeti.RingTheory.NovikovSeries.Convolution`.
* `TauCeti.NovikovSeries.instMul`: the convolution product, along multiplication.
* `TauCeti.NovikovSeries.instSemiring`, `TauCeti.NovikovSeries.instCommRing`, ...: the
  (commutative) (semi)ring structures, with unit the monomial `single 0 1`.
* `TauCeti.NovikovSeries.instAlgebra`: for an `S`-algebra `R`, Novikov series over `R` form an
  `S`-algebra, with `algebraMap S _ s = single 0 (algebraMap S R s)`.
* `TauCeti.NovikovSeries.coeffZeroRingEquiv`: over a trivial exponent group, Novikov series are
  identified with their constant coefficients.
* `TauCeti.NovikovSeries.ofAddMonoidAlgebra`: the group ring `R[H]` as a subring of Novikov
  series, by its coefficient map.
* `TauCeti.NovikovSeries.addMonoidAlgebraRingEquiv`: for the zero period map, the group ring
  `R[H]` is isomorphic to `Nov(R, H, 0)`.

## Main results

* `TauCeti.NovikovSeries.coeff_convolution_eq_sum`, `TauCeti.NovikovSeries.coeff_mul_eq_sum`:
  computing a coefficient of a convolution or a product over any finite set of pairs containing
  the pairs of support exponents.
* `TauCeti.NovikovSeries.coeff_mul_eq_finsum`: over an additive group, a coefficient of a product
  as a sum over the exponents of the first factor.
* `TauCeti.NovikovSeries.convolution_add_left`, `TauCeti.NovikovSeries.convolution_add_right`: the
  convolution is biadditive.
* `TauCeti.NovikovSeries.convolution_assoc`: convolution is associative along biadditive
  maps satisfying `B (B₁ x y) z = B' x (B₂ y z)`.
* `TauCeti.NovikovSeries.convolution_flip`: over a commutative exponent monoid, convolution
  along `B.flip` is convolution along `B` with the two series exchanged.
* `TauCeti.NovikovSeries.support_mul_subset`: the support of a product lies in the sum of the
  supports.
* `TauCeti.NovikovSeries.convolution_single_single`, `TauCeti.NovikovSeries.single_mul_single`
  and `TauCeti.NovikovSeries.single_pow`: monomials multiply by adding exponents.
* `TauCeti.NovikovSeries.unitsSingle`, `TauCeti.NovikovSeries.isUnit_single`: over an additive
  group, a monomial `u e^g` with unit coefficient is a unit, with inverse `u⁻¹ e^(-g)`.
* `TauCeti.NovikovSeries.ofAddMonoidAlgebra_injective`: the group ring embeds into Novikov series,
  and `TauCeti.NovikovSeries.mem_range_ofAddMonoidAlgebra_iff` identifies its image as the series
  of finite support.
  Over an additive group `H` and for nontrivial `R`, by
  `TauCeti.NovikovSeries.ofFinsupp_surjective_iff` this embedding is onto exactly when `N = 0`.
* `TauCeti.NovikovSeries.ofAddMonoidAlgebra_bijective_of_eq_zero`: for the zero period map every
  Novikov series is finitely supported, so the embedding is onto.

## References

* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
* A. Pajitnov, *Circle-valued Morse Theory*, de Gruyter 2006, Chapter 3.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524.
-/

public section

noncomputable section

open Finset Function

open scoped Pointwise

namespace TauCeti

namespace NovikovSeries

variable {R S H : Type*}

section Convolution

variable {U V W : Type*} [AddZeroClass H] {N : H →+ ℝ} [AddZeroClass V] [AddZeroClass W]
  [AddCommMonoid U]

/-- The convolution of Novikov series along an additive bilinear map `B`: the coefficient at `h`
is the finite sum of `B (v.coeff u) (w.coeff u')` over the pairs `(u, u')` of support exponents
with `u + u' = h`. The product of Novikov series is the convolution along multiplication. -/
def convolution (B : V →+ W →+ U) (v : NovikovSeries V H N) (w : NovikovSeries W H N) :
    NovikovSeries U H N where
  coeff h := ∑ p ∈ (finite_setOf_add_eq v w h).toFinset, B (v.coeff p.1) (w.coeff p.2)
  finite_lt C := ((finite_setOf_period_add_lt v w C).image fun p => p.1 + p.2).subset <| by
    rintro h ⟨hh, hC⟩
    obtain ⟨p, hp, -⟩ := exists_ne_zero_of_sum_ne_zero hh
    rw [Set.Finite.mem_toFinset] at hp
    exact ⟨p, ⟨by rw [hp.1]; exact hC, hp.2⟩, hp.1⟩

/-- The coefficient at `h` of a convolution, as a sum over the finite set of pairs of support
exponents adding up to `h`. -/
theorem coeff_convolution (B : V →+ W →+ U) (v : NovikovSeries V H N) (w : NovikovSeries W H N)
    (h : H) : (convolution B v w).coeff h =
      ∑ p ∈ (finite_setOf_add_eq v w h).toFinset, B (v.coeff p.1) (w.coeff p.2) :=
  (rfl)

/-- A coefficient of a convolution is the sum of `B (v.coeff p.1) (w.coeff p.2)` over any finite
set of pairs `p` with `p.1 + p.2 = h` containing every such pair of support exponents. -/
theorem coeff_convolution_eq_sum {B : V →+ W →+ U} {v : NovikovSeries V H N}
    {w : NovikovSeries W H N} {h : H} {s : Finset (H × H)} (hs : ∀ p ∈ s, p.1 + p.2 = h)
    (hvw : ∀ u u', u + u' = h → v.coeff u ≠ 0 → w.coeff u' ≠ 0 → (u, u') ∈ s) :
    (convolution B v w).coeff h = ∑ p ∈ s, B (v.coeff p.1) (w.coeff p.2) := by
  rw [coeff_convolution]
  refine sum_subset (fun p hp => ?_) fun p hps hp => ?_
  · rw [Set.Finite.mem_toFinset] at hp
    exact hvw p.1 p.2 hp.1 hp.2.1 hp.2.2
  · rw [Set.Finite.mem_toFinset] at hp
    by_cases hv : v.coeff p.1 = 0
    · rw [hv, map_zero, zero_apply]
    by_cases hw : w.coeff p.2 = 0
    · rw [hw, map_zero]
    exact absurd ⟨hs p hps, hv, hw⟩ hp

/-- A coefficient of a convolution as a sum over a finite set `F`, mapped injectively by `f` onto a
set of pairs adding up to `h` which contains every pair of support exponents. -/
theorem coeff_convolution_eq_sum_of_injOn {ι : Type*} {B : V →+ W →+ U}
    {v : NovikovSeries V H N} {w : NovikovSeries W H N} {h : H} {F : Finset ι} {f : ι → H × H}
    (hf : ∀ t ∈ F, (f t).1 + (f t).2 = h)
    (hvw : ∀ u u', u + u' = h → v.coeff u ≠ 0 → w.coeff u' ≠ 0 → ∃ t ∈ F, f t = (u, u'))
    (hinj : Set.InjOn f F) :
    (convolution B v w).coeff h = ∑ t ∈ F, B (v.coeff (f t).1) (w.coeff (f t).2) := by
  classical
  rw [coeff_convolution_eq_sum (s := F.image f) (fun p hp => ?_) fun u u' huu' hu hu' =>
    mem_image.2 (hvw u u' huu' hu hu'), sum_image hinj]
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
  exact hf t ht

/-- A coefficient of a convolution regrouped along the fibres of a map `f` from a finite set `T`
onto a set of pairs adding up to `h` which contains every pair of support exponents: if each term
`B (v.coeff u) (w.coeff u')` is the sum of `g` over the fibre of `f` above `(u, u')`, then the
coefficient is the sum of `g` over `T`. -/
private theorem coeff_convolution_eq_sum_fibre {ι : Type*} [DecidableEq H] {B : V →+ W →+ U}
    {v : NovikovSeries V H N} {w : NovikovSeries W H N} {h : H} {T : Finset ι} {f : ι → H × H}
    (g : ι → U) (hf : ∀ t ∈ T, (f t).1 + (f t).2 = h)
    (hvw : ∀ u u', u + u' = h → v.coeff u ≠ 0 → w.coeff u' ≠ 0 → ∃ t ∈ T, f t = (u, u'))
    (hg : ∀ t ∈ T, B (v.coeff (f t).1) (w.coeff (f t).2) = ∑ t' ∈ T with f t' = f t, g t') :
    (convolution B v w).coeff h = ∑ t ∈ T, g t := by
  rw [coeff_convolution_eq_sum (s := T.image f) (fun p hp => ?_) fun u u' huu' hu hu' =>
    mem_image.2 (hvw u u' huu' hu hu')]
  · exact sum_image' _ hg
  · obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
    exact hf t ht

/-- The coefficient at `h` of the convolution of `v` and `w` as a sum over the union of the pairs
of support exponents of `v₁, w₁` and of `v₂, w₂` adding up to `h`, provided these cover the pairs
of support exponents of `v, w`. -/
private theorem coeff_convolution_eq_sum_union [DecidableEq H] {B : V →+ W →+ U}
    {v : NovikovSeries V H N} {w : NovikovSeries W H N} (v₁ v₂ : NovikovSeries V H N)
    (w₁ w₂ : NovikovSeries W H N) {h : H}
    (hvw : ∀ u u', v.coeff u ≠ 0 → w.coeff u' ≠ 0 →
      v₁.coeff u ≠ 0 ∧ w₁.coeff u' ≠ 0 ∨ v₂.coeff u ≠ 0 ∧ w₂.coeff u' ≠ 0) :
    (convolution B v w).coeff h = ∑ p ∈ (finite_setOf_add_eq v₁ w₁ h).toFinset ∪
      (finite_setOf_add_eq v₂ w₂ h).toFinset, B (v.coeff p.1) (w.coeff p.2) := by
  refine coeff_convolution_eq_sum (fun p hp => ?_) fun u u' huu' hu hu' => ?_
  · rcases mem_union.1 hp with hp | hp <;> exact ((Set.Finite.mem_toFinset _).1 hp).1
  · rcases hvw u u' hu hu' with h₁ | h₂
    · exact mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨huu', h₁⟩)
    · exact mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨huu', h₂⟩)

/-- Convolution is additive in its first argument. -/
theorem convolution_add_left (B : V →+ W →+ U) (v v' : NovikovSeries V H N)
    (w : NovikovSeries W H N) :
    convolution B (v + v') w = convolution B v w + convolution B v' w := by
  classical
  ext h
  rw [coeff_add, coeff_convolution_eq_sum_union v v' w w fun u u' hu hu' => ?_,
    coeff_convolution_eq_sum_union v v' w w fun u u' hu hu' => Or.inl ⟨hu, hu'⟩,
    coeff_convolution_eq_sum_union v v' w w fun u u' hu hu' => Or.inr ⟨hu, hu'⟩,
    ← sum_add_distrib]
  · simp only [coeff_add, map_add, add_apply]
  · rw [coeff_add] at hu
    by_cases hv : v.coeff u = 0
    · exact Or.inr ⟨by rwa [hv, zero_add] at hu, hu'⟩
    · exact Or.inl ⟨hv, hu'⟩

/-- Convolution is additive in its second argument. -/
theorem convolution_add_right (B : V →+ W →+ U) (v : NovikovSeries V H N)
    (w w' : NovikovSeries W H N) :
    convolution B v (w + w') = convolution B v w + convolution B v w' := by
  classical
  ext h
  rw [coeff_add, coeff_convolution_eq_sum_union v v w w' fun u u' hu hu' => ?_,
    coeff_convolution_eq_sum_union v v w w' fun u u' hu hu' => Or.inl ⟨hu, hu'⟩,
    coeff_convolution_eq_sum_union v v w w' fun u u' hu hu' => Or.inr ⟨hu, hu'⟩,
    ← sum_add_distrib]
  · simp only [coeff_add, map_add]
  · rw [coeff_add] at hu'
    by_cases hw : w.coeff u' = 0
    · exact Or.inr ⟨hu, by rwa [hw, zero_add] at hu'⟩
    · exact Or.inl ⟨hu, hw⟩

/-- The convolution of two monomials is the monomial of the sum of their exponents. -/
@[simp]
theorem convolution_single_single (B : V →+ W →+ U) (g g' : H) (x : V) (y : W) :
    convolution B (single (N := N) g x) (single g' y) = single (g + g') (B x y) := by
  classical
  ext h
  rw [coeff_convolution_eq_sum (s := ({(g, g')} : Finset (H × H)).filter fun p => p.1 + p.2 = h)
    (fun p hp => (mem_filter.1 hp).2) fun u u' huu' hu hu' => ?_]
  · by_cases hh : h = g + g'
    · subst hh
      rw [filter_true_of_mem fun p hp => by rw [mem_singleton.1 hp], sum_singleton,
        coeff_single_same, coeff_single_same, coeff_single_same]
    · rw [coeff_single_of_ne hh]
      simp [filter_singleton, Ne.symm hh]
  · have hu : u = g := by_contra fun hug => hu (coeff_single_of_ne hug x)
    have hu' : u' = g' := by_contra fun hug' => hu' (coeff_single_of_ne hug' y)
    subst hu hu'
    exact mem_filter.2 ⟨mem_singleton_self _, huu'⟩

/-- Convolving on the left with a constant series `single 0 x` applies `B x` to each coefficient. -/
theorem coeff_convolution_single_zero_left (B : V →+ W →+ U) (x : V) (w : NovikovSeries W H N)
    (h : H) : (convolution B (single 0 x) w).coeff h = B x (w.coeff h) := by
  rw [coeff_convolution_eq_sum (s := {(0, h)}) (fun p hp => by rw [mem_singleton.1 hp, zero_add])
    fun u u' huu' hu _ => ?_, sum_singleton, coeff_single_same]
  have hu : u = 0 := by_contra fun hu0 => hu (coeff_single_of_ne hu0 x)
  subst hu
  rw [zero_add] at huu'
  rw [huu', mem_singleton]

/-- Convolving on the right with a constant series `single 0 y` applies `B · y` to each
coefficient. -/
theorem coeff_convolution_single_zero_right (B : V →+ W →+ U) (v : NovikovSeries V H N) (y : W)
    (h : H) : (convolution B v (single 0 y)).coeff h = B (v.coeff h) y := by
  rw [coeff_convolution_eq_sum (s := {(h, 0)}) (fun p hp => by rw [mem_singleton.1 hp, add_zero])
    fun u u' huu' _ hu' => ?_, sum_singleton, coeff_single_same]
  have hu' : u' = 0 := by_contra fun hu0 => hu' (coeff_single_of_ne hu0 y)
  subst hu'
  rw [add_zero] at huu'
  rw [huu', mem_singleton]

/-- A nonzero coefficient of a convolution comes from a pair of support exponents. -/
theorem exists_add_eq_of_coeff_convolution_ne_zero {B : V →+ W →+ U} {v : NovikovSeries V H N}
    {w : NovikovSeries W H N} {h : H} (hvw : (convolution B v w).coeff h ≠ 0) :
    ∃ u u', u + u' = h ∧ v.coeff u ≠ 0 ∧ w.coeff u' ≠ 0 := by
  obtain ⟨p, hp, -⟩ := exists_ne_zero_of_sum_ne_zero hvw
  rw [Set.Finite.mem_toFinset] at hp
  exact ⟨p.1, p.2, hp⟩

/-- Convolving with the zero series on the left gives zero. -/
@[simp]
theorem zero_convolution (B : V →+ W →+ U) (w : NovikovSeries W H N) :
    convolution B (0 : NovikovSeries V H N) w = 0 := by
  ext h
  simp [coeff_convolution]

/-- Convolving with the zero series on the right gives zero. -/
@[simp]
theorem convolution_zero (B : V →+ W →+ U) (v : NovikovSeries V H N) :
    convolution B v (0 : NovikovSeries W H N) = 0 := by
  ext h
  simp [coeff_convolution]

end Convolution

section ConvolutionAssoc

variable [AddMonoid H] {N : H →+ ℝ} {V₁ V₂ V₃ W W' U : Type*} [AddZeroClass V₁] [AddZeroClass V₂]
  [AddZeroClass V₃] [AddCommMonoid W] [AddCommMonoid W'] [AddCommMonoid U]

/-- The coefficient at `h` of an iterated convolution `(a ⋆ b) ⋆ c`, along `B₁` and then `B`, is
the sum of `B (B₁ (a.coeff u) (b.coeff v)) (c.coeff w)` over the finitely many triples of support
exponents with `u + v + w = h`. -/
theorem coeff_convolution_convolution_eq_sum (B₁ : V₁ →+ V₂ →+ W) (B : W →+ V₃ →+ U)
    (a : NovikovSeries V₁ H N) (b : NovikovSeries V₂ H N) (c : NovikovSeries V₃ H N) (h : H) :
    (convolution B (convolution B₁ a b) c).coeff h =
      ∑ t ∈ (finite_setOf_add_add_eq a b c h).toFinset,
        B (B₁ (a.coeff t.1) (b.coeff t.2.1)) (c.coeff t.2.2) := by
  classical
  set T := (finite_setOf_add_add_eq a b c h).toFinset
  have hT (t : H × H × H) : t ∈ T ↔ t.1 + t.2.1 + t.2.2 = h ∧ a.coeff t.1 ≠ 0 ∧
      b.coeff t.2.1 ≠ 0 ∧ c.coeff t.2.2 ≠ 0 :=
    Set.Finite.mem_toFinset _
  -- Group the triples by the outer pair `(u + v, w)`.
  refine coeff_convolution_eq_sum_fibre (f := fun t => (t.1 + t.2.1, t.2.2)) _
    (fun t ht => ((hT t).1 ht).1) (fun w z hwz hw hz => ?_) fun t ht => ?_
  · obtain ⟨u, v, huv, hu, hv⟩ := exists_add_eq_of_coeff_convolution_ne_zero hw
    exact ⟨(u, v, z), (hT _).2 ⟨by rw [huv, hwz], hu, hv, hz⟩, by rw [huv]⟩
  -- The inner coefficient `(a ⋆ b).coeff (u + v)` is a sum over the fibre through `t`.
  set F := T.filter fun t' => (t'.1 + t'.2.1, t'.2.2) = (t.1 + t.2.1, t.2.2)
  have hF (t' : H × H × H) (ht' : t' ∈ F) : t'.1 + t'.2.1 = t.1 + t.2.1 ∧ t'.2.2 = t.2.2 :=
    Prod.ext_iff.1 (mem_filter.1 ht').2
  rw [coeff_convolution_eq_sum_of_injOn (F := F) (f := fun t' => (t'.1, t'.2.1))
    (fun t' ht' => (hF t' ht').1) (fun u v huv hu hv => ?_) fun t₁ ht₁ t₂ ht₂ h₁₂ => ?_,
    map_sum, sum_apply]
  · exact sum_congr rfl fun t' ht' => by rw [(hF t' ht').2]
  · refine ⟨(u, v, t.2.2), mem_filter.2 ⟨(hT _).2 ⟨?_, hu, hv, ((hT t).1 ht).2.2.2⟩,
      by rw [huv]⟩, rfl⟩
    rw [huv]
    exact ((hT t).1 ht).1
  · simp only [Prod.mk.injEq] at h₁₂
    exact Prod.ext h₁₂.1 (Prod.ext h₁₂.2 ((hF t₁ ht₁).2.trans (hF t₂ ht₂).2.symm))

/-- The coefficient at `h` of an iterated convolution `a ⋆ (b ⋆ c)`, along `B₂` and then `B'`, is
the sum of `B' (a.coeff u) (B₂ (b.coeff v) (c.coeff w))` over the finitely many triples of support
exponents with `u + v + w = h`. -/
theorem coeff_convolution_convolution_eq_sum' (B₂ : V₂ →+ V₃ →+ W') (B' : V₁ →+ W' →+ U)
    (a : NovikovSeries V₁ H N) (b : NovikovSeries V₂ H N) (c : NovikovSeries V₃ H N) (h : H) :
    (convolution B' a (convolution B₂ b c)).coeff h =
      ∑ t ∈ (finite_setOf_add_add_eq a b c h).toFinset,
        B' (a.coeff t.1) (B₂ (b.coeff t.2.1) (c.coeff t.2.2)) := by
  classical
  set T := (finite_setOf_add_add_eq a b c h).toFinset
  have hT (t : H × H × H) : t ∈ T ↔ t.1 + t.2.1 + t.2.2 = h ∧ a.coeff t.1 ≠ 0 ∧
      b.coeff t.2.1 ≠ 0 ∧ c.coeff t.2.2 ≠ 0 :=
    Set.Finite.mem_toFinset _
  -- Group the triples by the outer pair `(u, v + w)`.
  refine coeff_convolution_eq_sum_fibre (f := fun t => (t.1, t.2.1 + t.2.2)) _
    (fun t ht => by rw [← add_assoc]; exact ((hT t).1 ht).1) (fun u w huw hu hw => ?_)
    fun t ht => ?_
  · obtain ⟨v, z, hvz, hv, hz⟩ := exists_add_eq_of_coeff_convolution_ne_zero hw
    exact ⟨(u, v, z), (hT _).2 ⟨by rw [add_assoc, hvz, huw], hu, hv, hz⟩, by rw [hvz]⟩
  -- The inner coefficient `(b ⋆ c).coeff (v + w)` is a sum over the fibre through `t`.
  set F := T.filter fun t' => (t'.1, t'.2.1 + t'.2.2) = (t.1, t.2.1 + t.2.2)
  have hF (t' : H × H × H) (ht' : t' ∈ F) : t'.1 = t.1 ∧ t'.2.1 + t'.2.2 = t.2.1 + t.2.2 :=
    Prod.ext_iff.1 (mem_filter.1 ht').2
  rw [coeff_convolution_eq_sum_of_injOn (F := F) (f := fun t' => t'.2)
    (fun t' ht' => (hF t' ht').2) (fun v z hvz hv hz => ?_)
    fun t₁ ht₁ t₂ ht₂ h₁₂ => Prod.ext ((hF t₁ ht₁).1.trans (hF t₂ ht₂).1.symm) h₁₂, map_sum]
  · exact sum_congr rfl fun t' ht' => by rw [(hF t' ht').1]
  · refine ⟨(t.1, v, z), mem_filter.2 ⟨(hT _).2 ⟨?_, ((hT t).1 ht).2.1, hv, hz⟩,
      by rw [hvz]⟩, rfl⟩
    rw [add_assoc, hvz, ← add_assoc]
    exact ((hT t).1 ht).1

/-- **Associativity of convolution.** Convolving along `B₁` and then `B` agrees with convolving
along `B₂` and then `B'` whenever the coefficient maps satisfy
`B (B₁ x y) z = B' x (B₂ y z)`. For `B₁ = B = B₂ = B'` the multiplication of a semiring this is the
associativity of the product of Novikov series; for scalar multiplication it is the law
`(a * b) • v = a • (b • v)`. -/
theorem convolution_assoc (B₁ : V₁ →+ V₂ →+ W) (B : W →+ V₃ →+ U) (B₂ : V₂ →+ V₃ →+ W')
    (B' : V₁ →+ W' →+ U) (hB : ∀ x y z, B (B₁ x y) z = B' x (B₂ y z))
    (a : NovikovSeries V₁ H N) (b : NovikovSeries V₂ H N) (c : NovikovSeries V₃ H N) :
    convolution B (convolution B₁ a b) c = convolution B' a (convolution B₂ b c) := by
  ext h
  rw [coeff_convolution_convolution_eq_sum, coeff_convolution_convolution_eq_sum']
  exact sum_congr rfl fun t _ => hB _ _ _

end ConvolutionAssoc

section ConvolutionFlip

variable [AddCommMonoid H] {N : H →+ ℝ} {U V W : Type*} [AddZeroClass V] [AddZeroClass W]
  [AddCommMonoid U]

/-- **Convolution along the flipped map.** Over a commutative exponent monoid, convolving `w` and
`v` along `B.flip` is convolving `v` and `w` along `B`. For the multiplication of a commutative
semiring this is the commutativity of the product of Novikov series. -/
theorem convolution_flip (B : V →+ W →+ U) (v : NovikovSeries V H N) (w : NovikovSeries W H N) :
    convolution B.flip w v = convolution B v w := by
  classical
  ext h
  set F := (finite_setOf_add_eq v w h).toFinset
  have hF (p : H × H) : p ∈ F ↔ p.1 + p.2 = h ∧ v.coeff p.1 ≠ 0 ∧ w.coeff p.2 ≠ 0 :=
    Set.Finite.mem_toFinset _
  rw [coeff_convolution B v w, coeff_convolution_eq_sum (s := F.image Prod.swap) (fun p hp => ?_)
    fun u u' huu' hu hu' => mem_image.2 ⟨(u', u), (hF _).2 ⟨by rw [add_comm, huu'], hu', hu⟩, rfl⟩,
    sum_image Prod.swap_injective.injOn]
  · exact sum_congr rfl fun p _ => AddMonoidHom.flip_apply _ _ _
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    rw [Prod.fst_swap, Prod.snd_swap, add_comm]
    exact ((hF q).1 hq).1

end ConvolutionFlip

section Mul

variable [AddZeroClass H] {N : H →+ ℝ} [NonUnitalNonAssocSemiring R]

/-- The convolution product of Novikov series: the coefficient of `a * b` at `h` is the finite
sum of `a.coeff u * b.coeff v` over the pairs `(u, v)` of support exponents with `u + v = h`. -/
instance instMul : Mul (NovikovSeries R H N) where
  mul := convolution AddMonoidHom.mul

/-- The product of Novikov series is their convolution along the multiplication of `R`. -/
theorem mul_eq_convolution (a b : NovikovSeries R H N) :
    a * b = convolution AddMonoidHom.mul a b :=
  (rfl)

/-- The coefficient of `a * b` at `h`, as a sum over the finite set of pairs of support exponents
adding up to `h`. -/
theorem coeff_mul (a b : NovikovSeries R H N) (h : H) :
    (a * b).coeff h = ∑ p ∈ (finite_setOf_add_eq a b h).toFinset, a.coeff p.1 * b.coeff p.2 :=
  (rfl)

/-- A coefficient of a product is the sum of `a.coeff p.1 * b.coeff p.2` over any finite set of
pairs `p` with `p.1 + p.2 = h` containing every such pair of support exponents. -/
theorem coeff_mul_eq_sum {a b : NovikovSeries R H N} {h : H} {s : Finset (H × H)}
    (hs : ∀ p ∈ s, p.1 + p.2 = h)
    (hab : ∀ u v, u + v = h → a.coeff u ≠ 0 → b.coeff v ≠ 0 → (u, v) ∈ s) :
    (a * b).coeff h = ∑ p ∈ s, a.coeff p.1 * b.coeff p.2 :=
  coeff_convolution_eq_sum hs hab

/-- A nonzero coefficient of a product comes from a pair of support exponents. -/
theorem exists_add_eq_of_coeff_mul_ne_zero {a b : NovikovSeries R H N} {h : H}
    (hab : (a * b).coeff h ≠ 0) : ∃ u v, u + v = h ∧ a.coeff u ≠ 0 ∧ b.coeff v ≠ 0 :=
  exists_add_eq_of_coeff_convolution_ne_zero hab

/-- The support of a product lies in the sum of the supports. -/
theorem support_mul_subset (a b : NovikovSeries R H N) :
    (a * b).support ⊆ a.support + b.support := fun h hh => by
  obtain ⟨u, v, huv, hu, hv⟩ := exists_add_eq_of_coeff_mul_ne_zero (mem_support.1 hh)
  exact ⟨u, mem_support.2 hu, v, mem_support.2 hv, huv⟩

/-- A coefficient of a product as a sum over a finite set `F`, mapped injectively by `f` onto a set
of pairs adding up to `h` which contains every pair of support exponents. -/
theorem coeff_mul_eq_sum_of_injOn {ι : Type*} {a b : NovikovSeries R H N} {h : H}
    {F : Finset ι} {f : ι → H × H} (hf : ∀ t ∈ F, (f t).1 + (f t).2 = h)
    (hab : ∀ u v, u + v = h → a.coeff u ≠ 0 → b.coeff v ≠ 0 → ∃ t ∈ F, f t = (u, v))
    (hinj : Set.InjOn f F) :
    (a * b).coeff h = ∑ t ∈ F, a.coeff (f t).1 * b.coeff (f t).2 :=
  coeff_convolution_eq_sum_of_injOn hf hab hinj

/-- Monomials multiply by adding exponents. -/
@[simp]
theorem single_mul_single (g g' : H) (r r' : R) :
    (single g r * single g' r' : NovikovSeries R H N) = single (g + g') (r * r') :=
  convolution_single_single _ g g' r r'

/-- Multiplying by a constant series `single 0 r` multiplies each coefficient on the left. -/
theorem coeff_single_zero_mul (r : R) (a : NovikovSeries R H N) (h : H) :
    (single 0 r * a).coeff h = r * a.coeff h :=
  coeff_convolution_single_zero_left _ r a h

/-- Multiplying by a constant series is scalar multiplication. -/
@[simp]
theorem single_zero_mul_eq_smul (r : R) (a : NovikovSeries R H N) : single 0 r * a = r • a := by
  ext h
  rw [coeff_single_zero_mul, coeff_smul, smul_eq_mul]

/-- Multiplying by a constant series `single 0 r` multiplies each coefficient on the right. -/
@[simp]
theorem coeff_mul_single_zero (a : NovikovSeries R H N) (r : R) (h : H) :
    (a * single 0 r).coeff h = a.coeff h * r :=
  coeff_convolution_single_zero_right _ a r h

/-- Multiplying on the left by the monomial `r e^g` shifts the exponents by `g`. -/
theorem coeff_single_mul_add [IsLeftCancelAdd H] (g : H) (r : R) (a : NovikovSeries R H N)
    (h : H) : (single g r * a).coeff (g + h) = r * a.coeff h := by
  rw [coeff_mul_eq_sum (s := {(g, h)}) (fun p hp => by rw [mem_singleton.1 hp])
    fun u v huv hu _ => ?_, sum_singleton, coeff_single_same]
  have hu : u = g := by_contra fun hug => hu (coeff_single_of_ne hug r)
  subst hu
  rw [mem_singleton, add_left_cancel huv]

/-- Multiplying on the right by the monomial `r e^g` shifts the exponents by `g`. -/
theorem coeff_mul_single_add [IsRightCancelAdd H] (a : NovikovSeries R H N) (g : H) (r : R)
    (h : H) : (a * single g r).coeff (h + g) = a.coeff h * r := by
  rw [coeff_mul_eq_sum (s := {(h, g)}) (fun p hp => by rw [mem_singleton.1 hp])
    fun u v huv _ hv => ?_, sum_singleton, coeff_single_same]
  have hv : v = g := by_contra fun hvg => hv (coeff_single_of_ne hvg r)
  subst hv
  rw [mem_singleton, add_right_cancel huv]

/-- Convolution distributes over addition. -/
instance instNonUnitalNonAssocSemiring : NonUnitalNonAssocSemiring (NovikovSeries R H N) where
  left_distrib := convolution_add_right _
  right_distrib := convolution_add_left _
  zero_mul := zero_convolution _
  mul_zero := convolution_zero _

end Mul

section Semiring

section AddZeroClass

variable [AddZeroClass H] {N : H →+ ℝ}

/-- The unit of convolution is the monomial `single 0 1`. -/
instance instOne [Zero R] [One R] : One (NovikovSeries R H N) where
  one := single 0 1

theorem one_def [Zero R] [One R] :
    (1 : NovikovSeries R H N) = single 0 1 :=
  rfl

@[simp]
theorem single_zero_one [Zero R] [One R] : (single 0 1 : NovikovSeries R H N) = 1 :=
  rfl

@[simp]
theorem coeff_one [Zero R] [One R] [DecidableEq H] (h : H) :
    (1 : NovikovSeries R H N).coeff h = if h = 0 then 1 else 0 := by
  rw [one_def, coeff_single, Pi.single_apply]

instance instNonAssocSemiring [NonAssocSemiring R] :
    NonAssocSemiring (NovikovSeries R H N) where
  one_mul a := by
    ext h
    rw [one_def, coeff_single_zero_mul, one_mul]
  mul_one a := by
    ext h
    rw [one_def, coeff_mul_single_zero, mul_one]

instance instNonUnitalNonAssocRing [NonUnitalNonAssocRing R] :
    NonUnitalNonAssocRing (NovikovSeries R H N) where

instance instNonAssocRing [NonAssocRing R] :
    NonAssocRing (NovikovSeries R H N) where

end AddZeroClass

section AddMonoid

variable [AddMonoid H] {N : H →+ ℝ}

/-- The coefficient at `h` of a triple product `a * b * c` is the sum of
`a.coeff u * b.coeff v * c.coeff w` over the finitely many triples of support exponents with
`u + v + w = h`. -/
theorem coeff_mul_mul_eq_sum [NonUnitalSemiring R] (a b c : NovikovSeries R H N) (h : H) :
    (a * b * c).coeff h = ∑ t ∈ (finite_setOf_add_add_eq a b c h).toFinset,
      a.coeff t.1 * b.coeff t.2.1 * c.coeff t.2.2 :=
  coeff_convolution_convolution_eq_sum _ _ a b c h

/-- Convolution is associative, by the uniform cutoff lemma
`NovikovSeries.finite_setOf_period_add_add_lt`. -/
instance instNonUnitalSemiring [NonUnitalSemiring R] :
    NonUnitalSemiring (NovikovSeries R H N) where
  mul_assoc := convolution_assoc _ _ _ _ mul_assoc

instance instSemiring [Semiring R] : Semiring (NovikovSeries R H N) where

instance instNonUnitalRing [NonUnitalRing R] :
    NonUnitalRing (NovikovSeries R H N) where

instance instRing [Ring R] : Ring (NovikovSeries R H N) where

/-- The powers of a monomial: `(r e^g) ^ n = r ^ n e^(n • g)`. -/
@[simp]
theorem single_pow [Semiring R] (g : H) (r : R) (n : ℕ) :
    (single g r : NovikovSeries R H N) ^ n = single (n • g) (r ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, single_mul_single, succ_nsmul, pow_succ]

/-- **A constant series is a unit exactly when its coefficient is.** The constant series `r e^0`
is invertible in the Novikov ring exactly when `r` is invertible in the coefficient ring, even
though the Novikov ring need not be a field or a domain. -/
@[simp]
theorem isUnit_single_zero_iff [Semiring R] {r : R} :
    IsUnit (single 0 r : NovikovSeries R H N) ↔ IsUnit r := by
  constructor
  · rintro ⟨u, hu⟩
    have h₁ := congrArg (coeff · 0) u.mul_inv
    have h₂ := congrArg (coeff · 0) u.inv_mul
    simp only [hu, coeff_single_zero_mul, coeff_mul_single_zero, one_def,
      coeff_single_same] at h₁ h₂
    exact isUnit_iff_exists.2 ⟨_, h₁, h₂⟩
  · rintro ⟨u, rfl⟩
    refine ⟨⟨single 0 u, single 0 ↑u⁻¹, ?_, ?_⟩, rfl⟩ <;>
      simp only [single_mul_single, add_zero, Units.mul_inv, Units.inv_mul, single_zero_one]

end AddMonoid

section AddCommMonoid

variable [AddCommMonoid H] {N : H →+ ℝ}

instance instNonUnitalCommSemiring [NonUnitalCommSemiring R] :
    NonUnitalCommSemiring (NovikovSeries R H N) where
  mul_comm a b := by
    rw [mul_eq_convolution, mul_eq_convolution, ← convolution_flip]
    congr 1
    ext x y
    exact mul_comm y x

instance instCommSemiring [CommSemiring R] :
    CommSemiring (NovikovSeries R H N) where

instance instNonUnitalCommRing [NonUnitalCommRing R] :
    NonUnitalCommRing (NovikovSeries R H N) where

instance instCommRing [CommRing R] : CommRing (NovikovSeries R H N) where

end AddCommMonoid

end Semiring

section Group

variable [AddGroup H] {N : H →+ ℝ}

/-- Multiplying on the left by a monomial shifts the exponents. -/
theorem coeff_single_mul [NonUnitalNonAssocSemiring R] (g : H) (r : R)
    (a : NovikovSeries R H N) (h : H) : (single g r * a).coeff h = r * a.coeff (-g + h) := by
  rw [← coeff_single_mul_add, add_neg_cancel_left]

/-- Multiplying on the right by a monomial shifts the exponents. -/
theorem coeff_mul_single [NonUnitalNonAssocSemiring R] (a : NovikovSeries R H N) (g : H) (r : R)
    (h : H) : (a * single g r).coeff h = a.coeff (h - g) * r := by
  rw [← coeff_mul_single_add, sub_add_cancel]

/-- The coefficient of `a * b` at `h` is the sum of `a.coeff u * b.coeff (-u + h)` over the
exponents `u`, of which finitely many contribute. -/
theorem coeff_mul_eq_finsum [NonUnitalNonAssocSemiring R] (a b : NovikovSeries R H N) (h : H) :
    (a * b).coeff h = ∑ᶠ u, a.coeff u * b.coeff (-u + h) := by
  have hinj : Function.Injective fun u : H => (u, -u + h) := fun _ _ huv => congrArg Prod.fst huv
  have hfin := (finite_setOf_add_eq a b h).preimage hinj.injOn
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun u hu => by
    simpa using And.intro (left_ne_zero_of_mul hu) (right_ne_zero_of_mul hu)]
  refine coeff_mul_eq_sum_of_injOn (f := fun u => (u, -u + h))
    (fun u _ => add_neg_cancel_left u h) (fun u v huv hu hv => ⟨u, ?_, ?_⟩) hinj.injOn
  · simp [← huv, hu, hv]
  · simp [← huv]

/-- The monomial `u e^g` with unit coefficient `u`, as a unit with inverse `u⁻¹ e^(-g)`. -/
def unitsSingle [Semiring R] (g : H) (u : Rˣ) : (NovikovSeries R H N)ˣ where
  val := single g u
  inv := single (-g) ↑u⁻¹
  val_inv := by simp
  inv_val := by simp

/-- The underlying series of `unitsSingle g u` is the monomial `u e^g`. -/
@[simp]
theorem val_unitsSingle [Semiring R] (g : H) (u : Rˣ) :
    ((unitsSingle g u : (NovikovSeries R H N)ˣ) : NovikovSeries R H N) = single g (u : R) :=
  (rfl)

/-- The inverse of `unitsSingle g u` is the monomial `u⁻¹ e^(-g)`. -/
@[simp]
theorem val_inv_unitsSingle [Semiring R] (g : H) (u : Rˣ) :
    (((unitsSingle g u)⁻¹ : (NovikovSeries R H N)ˣ) : NovikovSeries R H N) =
      single (-g) (↑u⁻¹ : R) :=
  (rfl)

/-- A monomial `r e^g` with unit coefficient is a unit. -/
theorem isUnit_single [Semiring R] (g : H) {r : R} (hr : IsUnit r) :
    IsUnit (single g r : NovikovSeries R H N) := by
  obtain ⟨u, rfl⟩ := hr
  exact ⟨unitsSingle g u, rfl⟩

end Group

section Algebra

variable [AddMonoid H] {N : H →+ ℝ} [CommSemiring S] [Semiring R] [Algebra S R]

/-- For an `S`-algebra `R`, Novikov series over `R` form an `S`-algebra: a scalar `s` acts as
the constant series `single 0 (algebraMap S R s)`. -/
instance instAlgebra : Algebra S (NovikovSeries R H N) where
  algebraMap :=
    { toFun s := single 0 (algebraMap S R s)
      map_one' := by rw [map_one, one_def]
      map_mul' s s' := by rw [map_mul, single_mul_single, add_zero]
      map_zero' := by rw [map_zero, single_zero]
      map_add' s s' := by rw [map_add, single_add] }
  commutes' s a := by
    ext h
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [coeff_single_zero_mul, coeff_mul_single_zero, Algebra.commutes]
  smul_def' s a := by
    ext h
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [coeff_single_zero_mul, coeff_smul, Algebra.smul_def]

@[simp]
theorem algebraMap_apply (s : S) :
    algebraMap S (NovikovSeries R H N) s = single 0 (algebraMap S R s) :=
  rfl

end Algebra

section AlgebraSelf

variable [AddMonoid H] {N : H →+ ℝ} [CommSemiring R]

/-- Over its own coefficient ring, the algebra map sends `r` to the constant series `r e^0`. -/
theorem algebraMap_self_apply (r : R) :
    algebraMap R (NovikovSeries R H N) r = single 0 r :=
  rfl

/-- Over its own coefficient ring, the algebra map is injective: distinct coefficients give distinct
constant series `r e^0` (`TauCeti.NovikovSeries.algebraMap_self_apply`). -/
instance : FaithfulSMul R (NovikovSeries R H N) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 fun r s h ↦
    single_injective (N := N) 0 (by simpa only [algebraMap_self_apply] using h)

end AlgebraSelf

section AddMonoidAlgebra

variable [AddMonoid H] {N : H →+ ℝ} [Semiring R]

open AddMonoidAlgebra in
/-- The group ring `R[H]` as a subring of Novikov series: an element is sent to the Novikov
series with the same (finitely supported) coefficients. -/
def ofAddMonoidAlgebra : R[H] →+* NovikovSeries R H N where
  toFun x := ofFinsupp x.coeff
  map_one' := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, ofFinsupp_single, one_def]
  map_mul' x y := by
    classical
    ext h
    rw [coeff_ofFinsupp, coeff_mul_eq_sum
      (s := (x.coeff.support ×ˢ y.coeff.support).filter fun p => p.1 + p.2 = h)
      (fun p hp => (mem_filter.1 hp).2) fun u v huv hu hv => mem_filter.2
        ⟨mem_product.2 ⟨Finsupp.mem_support_iff.2 (by rwa [coeff_ofFinsupp] at hu),
          Finsupp.mem_support_iff.2 (by rwa [coeff_ofFinsupp] at hv)⟩, huv⟩]
    simp only [coeff_ofFinsupp]
    rw [sum_filter, sum_product, AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
  map_zero' := map_zero ofFinsupp
  map_add' x y := map_add ofFinsupp x.coeff y.coeff

@[simp]
theorem coeff_ofAddMonoidAlgebra (x : AddMonoidAlgebra R H) :
    (ofAddMonoidAlgebra x : NovikovSeries R H N).coeff = x.coeff :=
  coeff_ofFinsupp x.coeff

@[simp]
theorem ofAddMonoidAlgebra_single (h : H) (r : R) :
    (ofAddMonoidAlgebra (AddMonoidAlgebra.single h r) : NovikovSeries R H N) = single h r :=
  ofFinsupp_single h r

theorem ofAddMonoidAlgebra_injective :
    Injective (ofAddMonoidAlgebra : AddMonoidAlgebra R H → NovikovSeries R H N) :=
  fun _ _ hxy => AddMonoidAlgebra.coeff_injective (ofFinsupp_injective hxy)

/-- A Novikov series comes from the group ring exactly when its support is finite. -/
theorem mem_range_ofAddMonoidAlgebra_iff {a : NovikovSeries R H N} :
    a ∈ Set.range (ofAddMonoidAlgebra : AddMonoidAlgebra R H → NovikovSeries R H N) ↔
      a.support.Finite := by
  rw [← mem_range_ofFinsupp_iff]
  exact ⟨fun ⟨x, hx⟩ => ⟨x.coeff, hx⟩, fun ⟨f, hf⟩ => ⟨.ofCoeff f, hf⟩⟩

/-- For the zero period map every Novikov series is finitely supported, so the inclusion of the
group ring is bijective. -/
theorem ofAddMonoidAlgebra_bijective_of_eq_zero (hN : N = 0) :
    Bijective (ofAddMonoidAlgebra : AddMonoidAlgebra R H → NovikovSeries R H N) :=
  ⟨ofAddMonoidAlgebra_injective, fun a => mem_range_ofAddMonoidAlgebra_iff.2 <|
    (a.finite_lt 1).subset fun _ hh => ⟨mem_support.1 hh, by simp [hN]⟩⟩

/-- **The group ring as the Novikov series of the zero period map.** For `N = 0`, the inclusion of
the group ring `R[H]` into `Nov(R, H, N)` is a ring isomorphism. -/
def addMonoidAlgebraRingEquiv (hN : N = 0) :
    AddMonoidAlgebra R H ≃+* NovikovSeries R H N :=
  RingEquiv.ofBijective ofAddMonoidAlgebra (ofAddMonoidAlgebra_bijective_of_eq_zero hN)

/-- The group-ring isomorphism for the zero period map is the inclusion of the group ring. -/
@[simp]
theorem addMonoidAlgebraRingEquiv_apply (hN : N = 0) (x : AddMonoidAlgebra R H) :
    addMonoidAlgebraRingEquiv hN x = ofAddMonoidAlgebra x :=
  (rfl)

/-- The inverse of the group-ring isomorphism for the zero period map keeps the coefficients. -/
@[simp]
theorem coeff_addMonoidAlgebraRingEquiv_symm_apply (hN : N = 0) (a : NovikovSeries R H N) (h : H) :
    ((addMonoidAlgebraRingEquiv hN).symm a).coeff h = a.coeff h := by
  rw [← coeff_ofAddMonoidAlgebra (N := N), ← addMonoidAlgebraRingEquiv_apply hN,
    RingEquiv.apply_symm_apply]

end AddMonoidAlgebra

section Subsingleton

variable [AddZeroClass H] [Subsingleton H] {N : H →+ ℝ}

/-- **Novikov series over a trivial exponent group are their constant coefficients.** Taking the
coefficient at `0` is a ring isomorphism onto `R`, with inverse `r ↦ single 0 r`. -/
def coeffZeroRingEquiv [NonUnitalNonAssocSemiring R] : NovikovSeries R H N ≃+* R where
  toFun a := a.coeff 0
  invFun r := single 0 r
  left_inv := single_zero_coeff_zero
  right_inv := coeff_single_same 0
  map_mul' a b := by
    conv_lhs => rw [← single_zero_coeff_zero a, ← single_zero_coeff_zero b]
    rw [single_mul_single, add_zero, coeff_single_same]
  map_add' a b := coeff_add a b 0

@[simp]
theorem coeffZeroRingEquiv_apply [NonUnitalNonAssocSemiring R] (a : NovikovSeries R H N) :
    coeffZeroRingEquiv a = a.coeff 0 :=
  (rfl)

@[simp]
theorem coeffZeroRingEquiv_symm_apply [NonUnitalNonAssocSemiring R] (r : R) :
    (coeffZeroRingEquiv (N := N)).symm r = single (0 : H) r :=
  (rfl)

end Subsingleton

section Coefficients

/-! ### Coefficients in an ideal -/

variable {R H : Type*} [CommSemiring R] [AddMonoid H] {N : H →+ ℝ}

/-- If the coefficients of `a` lie in an ideal `I` and those of `b` lie in `J`, then the
coefficients of `a * b` lie in `I * J`. -/
theorem coeff_mul_mem_mul {I J : Ideal R} {a b : NovikovSeries R H N} (ha : ∀ h, a.coeff h ∈ I)
    (hb : ∀ h, b.coeff h ∈ J) (h : H) : (a * b).coeff h ∈ I * J := by
  rw [coeff_mul]
  exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_mul (ha p.1) (hb p.2)

/-- If the coefficients of `a` lie in an ideal `I`, then those of `a ^ n` lie in `I ^ n`. -/
theorem coeff_pow_mem_pow {I : Ideal R} {a : NovikovSeries R H N} (ha : ∀ h, a.coeff h ∈ I)
    (n : ℕ) (h : H) : (a ^ n).coeff h ∈ I ^ n := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_mem_mul ih ha h

end Coefficients

end NovikovSeries

end TauCeti
