/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Order.PiLex
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Perfect
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Topology.Embedding.Cantor
import TauCeti.Topology.Instances.CantorSpace.Characterization
import TauCeti.Topology.Instances.CantorSpace.Lex
import TauCeti.Topology.Perfect

/-!
# Sierpiński's characterization of the rationals

Sierpiński's theorem says that `ℚ` is, up to homeomorphism, the only nonempty, countable,
metrizable space without isolated points (`TauCeti.nonempty_homeomorph_rat_iff`).

The proof equips such a space `X` with a linear order whose order topology is the topology of `X`,
and which is dense and has no least or greatest element; Cantor's back-and-forth theorem
`Order.iso_of_countable_dense` then gives an order isomorphism `X ≃o ℚ`, which is a homeomorphism
of order topologies. The order comes from Cantor space `ℕ → Bool`.

* A countable metrizable space is second countable and zero-dimensional, so it embeds in Cantor
  space. The closure of the image of a space without isolated points is a nonempty compact
  perfect subset of Cantor space, hence homeomorphic to Cantor space by Brouwer's theorem, and so
  `X` embeds in Cantor space with dense range (`TauCeti.exists_isEmbedding_denseRange_nat_bool`).
* The eventually constant sequences are countable, and so are their translates by the countably
  many points of the image under coordinatewise addition modulo `2`. Cantor space is uncountable,
  so a translation avoids them all: `X` embeds in Cantor space with dense range and with
  infinitely many values `true` and infinitely many values `false` in every point of the image
  (`TauCeti.exists_isEmbedding_denseRange_nat_bool_frequently`).
* Pulling back the lexicographic order along such an embedding gives the required order
  (`TauCeti.orderTopology_of_isInducing_nat_bool` and its companions). A point `f x` has a `true`
  at arbitrarily late positions, and changing one of them to `false` and the later bits at will
  gives, by density, points of the image below `f x` and arbitrarily close to it; symmetrically
  above. So every cylinder around `f x` contains an interval around `x`, while the lexicographic
  rays are open.

## Main results

* `TauCeti.exists_isEmbedding_denseRange_nat_bool`: a nonempty second countable T0
  zero-dimensional space without isolated points embeds in Cantor space with dense range.
* `TauCeti.exists_isEmbedding_denseRange_nat_bool_frequently`: if moreover the space is countable,
  the embedding can be chosen so that no point of its image is eventually constant.
* `TauCeti.orderTopology_of_isInducing_nat_bool`: the lexicographic order pulled back along such
  an embedding induces the topology of the space.
* `TauCeti.nonempty_homeomorph_rat`, `TauCeti.nonempty_homeomorph_rat_iff`: Sierpiński's theorem.

## References

* W. Sierpiński, *Sur une propriété topologique des ensembles dénombrables denses en soi*,
  Fund. Math. 1 (1920), 11–16.
* M. Francis, *Two topological uniqueness theorems for spaces of real numbers*,
  arXiv:1210.1008 (2012), Theorem 2.
-/

public section

open Filter Function Set Topology TopologicalSpace

namespace TauCeti

variable {X : Type*}

section Embedding

variable [TopologicalSpace X]

/-- A nonempty second countable T0 zero-dimensional space without isolated points embeds in Cantor
space `ℕ → Bool` with dense range. -/
theorem exists_isEmbedding_denseRange_nat_bool [Nonempty X] [T0Space X]
    [SecondCountableTopology X] [ZeroDimensionalSpace X] [PerfectSpace X] :
    ∃ f : X → ℕ → Bool, IsEmbedding f ∧ DenseRange f := by
  obtain ⟨f, hf⟩ := exists_isEmbedding_nat_bool_iff.2 ⟨‹_›, ‹_›, ‹_›⟩
  -- The closure `K` of the range of `f` is a copy of Cantor space, by Brouwer's theorem.
  set K := closure (range f)
  have hfK : ∀ x, f x ∈ K := fun x => subset_closure (mem_range_self x)
  have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have : Nonempty K := ⟨⟨f (Classical.arbitrary X), hfK _⟩⟩
  have : PerfectSpace K := by
    rw [← IsEmbedding.subtypeVal.preperfect_range, Subtype.range_coe]
    exact (hf.preperfect_range.2 ‹_›).perfect_closure.preperfect
  obtain ⟨e⟩ := nonempty_homeomorph_cantor (X := K)
  have hd : DenseRange (codRestrict f K hfK) := by
    rw [DenseRange, range_codRestrict, Subtype.dense_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 subset_closure]
  exact ⟨e ∘ codRestrict f K hfK, e.isEmbedding.comp (hf.codRestrict K hfK),
    e.surjective.denseRange.comp hd e.continuous⟩

/-- The sequences in `ℕ → Bool` that are eventually equal to `b` form a countable set. -/
private theorem countable_setOf_eventually_eq (b : Bool) :
    {s : ℕ → Bool | ∀ᶠ n in atTop, s n = b}.Countable := by
  refine (countable_range fun F : Finset ℕ => fun n => if n ∈ F then !b else b).mono ?_
  rintro s hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs
  refine ⟨(Finset.range N).filter fun n => s n ≠ b, funext fun n => ?_⟩
  by_cases hn : n < N <;> cases b <;> cases h : s n <;> simp_all

/-- Cantor space `ℕ → Bool` is uncountable. -/
private theorem not_countable_nat_bool : ¬ (univ : Set (ℕ → Bool)).Countable := fun h => by
  have := countable_univ_iff.1 h
  obtain ⟨u, hu⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨b, hb⟩ := exists_fixed_point_of_surjective u hu not
  exact Bool.not_ne_self b hb

/-- A nonempty countable second countable T0 zero-dimensional space without isolated points embeds
in Cantor space `ℕ → Bool` with dense range, so that every point of the image takes each value
`true` and `false` infinitely often. -/
theorem exists_isEmbedding_denseRange_nat_bool_frequently [Nonempty X] [Countable X] [T0Space X]
    [SecondCountableTopology X] [ZeroDimensionalSpace X] [PerfectSpace X] :
    ∃ f : X → ℕ → Bool, IsEmbedding f ∧ DenseRange f ∧ ∀ x b, ∃ᶠ n in atTop, f x n = b := by
  obtain ⟨g, hg, hd⟩ := exists_isEmbedding_denseRange_nat_bool (X := X)
  -- Translate by a sequence `t`, adding coordinatewise modulo `2` (exclusive or), outside the
  -- countable set of translations moving some point of the image to an eventually constant one.
  set T := ⋃ x, ⋃ b, (g x + ·) '' {s : ℕ → Bool | ∀ᶠ n in atTop, s n = b}
  have hT : T.Countable :=
    countable_iUnion fun x => countable_iUnion fun b => (countable_setOf_eventually_eq b).image _
  obtain ⟨t, -, ht⟩ := exists_of_ssubset
    (ssubset_univ_iff.2 fun h => not_countable_nat_bool (h ▸ hT))
  refine ⟨Homeomorph.addLeft t ∘ g, (Homeomorph.addLeft t).isEmbedding.comp hg,
    (Homeomorph.addLeft t).surjective.denseRange.comp hd (Homeomorph.addLeft t).continuous,
    fun x b => ?_⟩
  by_contra hfreq
  refine ht (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨!b, ⟨t + g x, ?_, ?_⟩⟩⟩)
  · simpa [Bool.eq_not_iff] using not_frequently.1 hfreq
  · ext n
    simp only [Pi.add_apply]
    rw [add_left_comm, BooleanRing.add_self, add_zero]

end Embedding

section LexOrder

/-! ### The lexicographic order pulled back from Cantor space -/

variable {f : X → ℕ → Bool}

/-- If `f` has dense range, every point `x` has points `y` of the domain whose images agree with
`f x` before a given index `k` and differ from it at `k`. -/
private theorem exists_apply_eq_not (hd : DenseRange f) (x : X) (k : ℕ) :
    ∃ y, (∀ j < k, f y j = f x j) ∧ f y k = !f x k := by
  obtain ⟨y, hy⟩ := hd.exists_mem_open
    (PiNat.isOpen_cylinder (E := fun _ => Bool) (update (f x) k (!f x k)) (k + 1))
    ⟨_, PiNat.self_mem_cylinder _ _⟩
  rw [PiNat.mem_cylinder_iff] at hy
  refine ⟨y, fun j hj => ?_, ?_⟩
  · rw [hy j (by omega), update_of_ne hj.ne]
  · rw [hy k (by omega), update_self]

variable [LinearOrder X]

/-- If the order of `X` is pulled back from the lexicographic order along `f` and `f` has dense
range, then below every point `x` with `f x k = true` there is a point whose image agrees with
`f x` before `k`. -/
private theorem exists_lt_forall_lt_apply_eq (hd : DenseRange f)
    (hlt : ∀ x y, x < y ↔ toLex (f x) < toLex (f y)) {x : X} {k : ℕ} (hk : f x k = true) :
    ∃ y < x, ∀ j < k, f y j = f x j := by
  obtain ⟨y, hyj, hyk⟩ := exists_apply_eq_not hd x k
  refine ⟨y, (hlt y x).2 ⟨k, fun j hj => hyj j hj, ?_⟩, hyj⟩
  simp [hk, hyk]

/-- If the order of `X` is pulled back from the lexicographic order along `f` and `f` has dense
range, then above every point `x` with `f x k = false` there is a point whose image agrees with
`f x` before `k`. -/
private theorem exists_gt_forall_lt_apply_eq (hd : DenseRange f)
    (hlt : ∀ x y, x < y ↔ toLex (f x) < toLex (f y)) {x : X} {k : ℕ} (hk : f x k = false) :
    ∃ y > x, ∀ j < k, f y j = f x j := by
  obtain ⟨y, hyj, hyk⟩ := exists_apply_eq_not hd x k
  refine ⟨y, (hlt x y).2 ⟨k, fun j hj => (hyj j hj).symm, ?_⟩, hyj⟩
  simp [hk, hyk]

/-- Let `f : X → ℕ → Bool` be an inducing map with dense range, every value of which takes each
value `true` and `false` infinitely often. If the order of `X` is pulled back from the
lexicographic order along `f`, then the topology of `X` is its order topology. -/
theorem orderTopology_of_isInducing_nat_bool [TopologicalSpace X] (hf : IsInducing f)
    (hd : DenseRange f) (hfreq : ∀ x b, ∃ᶠ n in atTop, f x n = b)
    (hlt : ∀ x y, x < y ↔ toLex (f x) < toLex (f y)) : OrderTopology X := by
  refine ⟨le_antisymm (le_generateFrom ?_) ?_⟩
  · -- The open rays are preimages of open lexicographic rays of Cantor space.
    rintro _ ⟨a, rfl | rfl⟩
    · simpa only [Ioi, hlt, preimage_ofPred_eq] using
        (PiNat.isOpen_setOf_toLex_lt (f a)).preimage hf.continuous
    · simpa only [Iio, hlt, preimage_ofPred_eq] using
        (PiNat.isOpen_setOf_lt_toLex (f a)).preimage hf.continuous
  -- The topology of `X` has the basis of preimages of cylinders; every point of such a preimage
  -- lies in an open interval inside it.
  rw [(hf.isTopologicalBasis (PiNat.isTopologicalBasis_cylinders fun _ => Bool)).eq_generateFrom]
  refine le_generateFrom ?_
  rintro _ ⟨_, ⟨y, n, rfl⟩, rfl⟩
  refine @isOpen_iff_forall_mem_open _ (Preorder.topology X) |>.2 fun x hx => ?_
  obtain ⟨k, hkn, hk⟩ := ((hfreq x true).forall_exists_of_atTop n)
  obtain ⟨k', hkn', hk'⟩ := ((hfreq x false).forall_exists_of_atTop n)
  obtain ⟨a, hax, ha⟩ := exists_lt_forall_lt_apply_eq hd hlt hk
  obtain ⟨b, hxb, hb⟩ := exists_gt_forall_lt_apply_eq hd hlt hk'
  refine ⟨Ioo a b, fun z ⟨haz, hzb⟩ => ?_, ?_, hax, hxb⟩
  · -- The images of `a` and `b` agree with `f x` before `n`, hence so does that of `z`.
    have hz := PiNat.mem_cylinder_of_toLex_lt_of_toLex_lt (n := n) ((hlt a z).1 haz)
      ((hlt z b).1 hzb) (PiNat.mem_cylinder_iff.2 fun j hj => by
        rw [hb j (by omega), ha j (by omega)])
    simp only [mem_preimage, PiNat.mem_cylinder_iff] at hx hz ⊢
    intro j hj
    rw [hz j hj, ha j (by omega), hx j hj]
  · exact @IsOpen.inter _ (Preorder.topology X) _ _
      (isOpen_generateFrom_of_mem ⟨a, Or.inl rfl⟩) (isOpen_generateFrom_of_mem ⟨b, Or.inr rfl⟩)

/-- If the order of `X` is pulled back from the lexicographic order along a map `f` with dense
range, every value of which takes the value `false` infinitely often, then the order is dense. -/
theorem denselyOrdered_of_denseRange_nat_bool (hd : DenseRange f)
    (hfalse : ∀ x, ∃ᶠ n in atTop, f x n = false)
    (hlt : ∀ x y, x < y ↔ toLex (f x) < toLex (f y)) : DenselyOrdered X := by
  refine ⟨fun x z hxz => ?_⟩
  obtain ⟨i, hi, hxzi⟩ := (hlt x z).1 hxz
  obtain ⟨k, hik, hk⟩ := (hfalse x).forall_exists_of_atTop (i + 1)
  obtain ⟨y, hxy, hy⟩ := exists_gt_forall_lt_apply_eq hd hlt hk
  refine ⟨y, hxy, (hlt y z).2 ⟨i, fun j hj => ?_, ?_⟩⟩
  · simpa [hy j (by omega)] using hi j hj
  · simpa [hy i (by omega)] using hxzi

/-- If the order of `X` is pulled back from the lexicographic order along a map `f` with dense
range, every value of which takes the value `false` somewhere, then `X` has no greatest element. -/
theorem noMaxOrder_of_denseRange_nat_bool (hd : DenseRange f)
    (hfalse : ∀ x, ∃ n, f x n = false)
    (hlt : ∀ x y, x < y ↔ toLex (f x) < toLex (f y)) : NoMaxOrder X :=
  ⟨fun x => (hfalse x).elim fun _ hk => (exists_gt_forall_lt_apply_eq hd hlt hk).imp
    fun _ h => h.1⟩

/-- If the order of `X` is pulled back from the lexicographic order along a map `f` with dense
range, every value of which takes the value `true` somewhere, then `X` has no least element. -/
theorem noMinOrder_of_denseRange_nat_bool (hd : DenseRange f)
    (htrue : ∀ x, ∃ n, f x n = true)
    (hlt : ∀ x y, x < y ↔ toLex (f x) < toLex (f y)) : NoMinOrder X :=
  ⟨fun x => (htrue x).elim fun _ hk => (exists_lt_forall_lt_apply_eq hd hlt hk).imp
    fun _ h => h.1⟩

end LexOrder

/-- **Sierpiński's theorem**, the direction producing a homeomorphism: a nonempty countable
metrizable space without isolated points is homeomorphic to `ℚ`. -/
theorem nonempty_homeomorph_rat [TopologicalSpace X] [Nonempty X] [Countable X]
    [MetrizableSpace X] [PerfectSpace X] : Nonempty (X ≃ₜ ℚ) := by
  obtain ⟨f, hf, hd, hfreq⟩ := exists_isEmbedding_denseRange_nat_bool_frequently (X := X)
  let : LinearOrder X := LinearOrder.lift' (fun x => toLex (f x)) hf.injective
  have hlt : ∀ x y : X, x < y ↔ toLex (f x) < toLex (f y) := fun _ _ => Iff.rfl
  have := orderTopology_of_isInducing_nat_bool hf.isInducing hd hfreq hlt
  have := denselyOrdered_of_denseRange_nat_bool hd (fun x => hfreq x false) hlt
  have := noMaxOrder_of_denseRange_nat_bool hd (fun x => (hfreq x false).exists) hlt
  have := noMinOrder_of_denseRange_nat_bool hd (fun x => (hfreq x true).exists) hlt
  obtain ⟨e⟩ := Order.iso_of_countable_dense X ℚ
  exact ⟨e.toHomeomorph⟩

/-- **Sierpiński's theorem**: a topological space is homeomorphic to `ℚ` if and only if it is
nonempty, countable, metrizable and has no isolated points. -/
theorem nonempty_homeomorph_rat_iff (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ ℚ) ↔ Nonempty X ∧ Countable X ∧ MetrizableSpace X ∧ PerfectSpace X := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨h.symm 0⟩, h.injective.countable, h.isEmbedding.metrizableSpace,
      h.symm.perfectSpace⟩
  · rintro ⟨_, _, _, _⟩
    exact nonempty_homeomorph_rat

end TauCeti
