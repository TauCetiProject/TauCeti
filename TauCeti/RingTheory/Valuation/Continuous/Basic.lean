/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Topology.Algebra.WithZeroTopology
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.RingTheory.Valuation.LtAddSubgroup

/-!
# Continuous valuations

**Wedhorn, *Adic Spaces* (arXiv:1910.05934v1), Definition 7.7 and Remarks 7.8, 7.9.**

`IsContinuous v` here says every `{a | v a < v b}` is open, the quantifier running over the
values `v` **attains**. Wedhorn's Definition 7.7 instead runs it over the whole value group
`Γ_v`, whose general element is a ratio `v b / v c`. The two say the same thing as soon as
right multiplication is continuous — `isOpen_lt_div` is precisely that step, and carries
`[ContinuousConstSMul Aᵐᵒᵖ A]` for it — but the definition itself asks for no such hypothesis, so
`IsContinuous` is the attained-value predicate and not literally Wedhorn's.

Wedhorn works over a topological ring throughout, but the compatibility is only needed where it
is used, so it is asked for per result rather than up front: the definition itself needs no more
than a topology on `A`, the ratio results need only continuity of right multiplication
(`[ContinuousConstSMul Aᵐᵒᵖ A]`; `isOpen_le_div` also wants the additive side), the translation
results need `[SeparatelyContinuousAdd A]` — only translation by a *fixed* element is ever
used, on either side — and `isContinuous_iff_continuous` needs both. `A` is a `Ring`;
commutativity enters only in `IsContinuous.isClosed_supp` and `isContinuous_of_isOpen_supp`,
because Mathlib's `Valuation.supp` is an ideal of a commutative ring.

The codomain is treated the same way. Mathlib's `Valuation` is valued in a
`LinearOrderedCommMonoidWithZero`, and so is most of this file. A `LinearOrderedCommGroupWithZero`
is needed for two reasons — writing down a ratio `v b / v c`, and `WithZeroTopology`, whose
instance is stated on the group — so the five results that need either are gathered in a section
asking for it.

## The quantifier ranges over the value group, not over the codomain

Wedhorn quantifies `γ` over `Γ_v`, and that is load-bearing rather than incidental. Asking
instead for `{a | v a < γ}` to be open for every `γ` in the ambient codomain `Γ₀` **can be
strictly stronger** once `Γ₀` is larger than `Γ_v ∪ {0}` — not always, since on a discrete `A`
both conditions hold outright — and where it is stronger it is **not an invariant of the
equivalence class** of `v`, so it cannot cut out a subset of `Spv A`.

A witness: take `A = ℤ_p`, and let `w : A → (ℝ_{>0} ×ₗ p^ℤ) ∪ {0}` send `a ≠ 0` to `(1, |a|_p)`,
the order being lexicographic with the first coordinate dominant. Then `w` is equivalent to the
`p`-adic valuation, but for `γ = (1/2, 1)` — nonzero, yet below every nonzero value of `w` — the
set `{a | w a < γ}` is `{0}`, which is not open. The `p`-adic valuation into its own value group
has no such `γ` available.

So `IsContinuous` is stated by quantifying over the **values** `v b`. Nothing of Wedhorn's
condition is lost: every element of `Γ_v` is a ratio `v b / v c`, and `IsContinuous.isOpen_lt_div`
recovers those — though only once right multiplication is continuous, which is why that lemma,
and not the definition, carries `[ContinuousConstSMul Aᵐᵒᵖ A]`. Phrased this way the defining
sets are *literally equal* for equivalent valuations, which is
`Valuation.IsEquiv.isContinuous_iff`.

## Main definitions

* `Valuation.IsContinuous` : continuity of a valuation, in attained-value form. It
  recovers **Definition 7.7** under `[ContinuousConstSMul Aᵐᵒᵖ A]`, via `isOpen_lt_div`.

## Main results

* `Valuation.IsEquiv.isContinuous_iff` : continuity depends only on the equivalence class, so it
  descends to the valuation spectrum.
* `Valuation.IsContinuous.isOpen_lt_div` and
  `Valuation.isContinuous_iff_forall_isOpen_lt_div` : the defining sets for an arbitrary
  element `v b / v c` of the value group — Wedhorn's quantifier in full, as an elimination rule
  and as an equivalence.
* `Valuation.isContinuous_of_continuous` : the easy half of Remark 7.8(1), needing no
  hypothesis on `A` beyond its topology.
* `Valuation.isContinuous_iff_continuous` : **Remark 7.8(1)**, that once the nonzero attained
  ratios are coinitial in `Γ₀ \ {0}` — in particular on a codomain no larger than `Γ_v ∪ {0}` —
  continuity is ordinary continuity into `WithZeroTopology`.
* `Valuation.isContinuous_iff_of_hasBasis_nhds_zero` : continuity tested against a basis of
  neighbourhoods of `0`, under `[SeparatelyContinuousAdd A]`.
* `Valuation.IsContinuous.isOpen_le_div` : the forward implication of **Remark 7.8(3)**, that for
  a continuous valuation the non-strict sets `{a | v a ≤ γ}` are open too, again for every `γ` of
  the value group; `IsContinuous.isOpen_le` is its attained-value case. The converse is not proved
  here, and it can fail when the value group is trivial: see `IsContinuous.isOpen_le_div`.
* `Valuation.isContinuous_of_discreteTopology` : **Remark 7.8(2)**, every valuation on
  a discrete ring is continuous.
* `Valuation.IsContinuous.isClosed_ge` : attained superlevel sets `{a | v b ≤ v a}` are closed,
  needing only a topology on `A`.
* `Valuation.IsContinuous.isOpen_gt` and `Valuation.IsContinuous.isClosed_le` : strict superlevel
  sets `{a | γ < v a}` are open and closed balls `{a | v a ≤ γ}` are closed for arbitrary `γ : Γ₀`
  under `[SeparatelyContinuousAdd A]`.
* `Valuation.IsContinuous.comap` : **Remark 7.9**, continuity is inherited along a
  continuous ring homomorphism.
* `Valuation.IsContinuous.of_lt_imp_lt` : a valuation that preserves the strict comparisons and
  the zeros of a continuous valuation is continuous.
* `Valuation.IsContinuous.isEquiv_of_dense` : two continuous valuations with the same zeros that
  agree in their comparisons on a dense subset are equivalent.
* `Valuation.IsContinuous.isClosed_supp` : the support of a continuous valuation is closed.
* `Valuation.isContinuous_of_isOpen_supp` : a valuation with open support is continuous.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definition 7.7 and Remarks 7.8, 7.9.

## Provenance

The corresponding development in AINTLIB (`github.com/CBirkbeck/AINTLIB`, Apache-2.0), branch
`dev/adic-spaces` at commit `37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c`, project
`projects/AdicSpaces/`, file `Adic spaces/ContinuousValuations.lean`, was consulted rather than
copied, and the definition here deliberately differs from it.

AINTLIB defines `Valuation.IsContinuous v` as `∀ (γ : Γ₀), IsOpen {a | v a < γ}` — the
ambient-codomain form. By the witness above that is strictly stronger than Definition 7.7 and is
not preserved by `Valuation.IsEquiv`, so it cannot descend to `Spv A`; AINTLIB's own transfer
lemma `isContinuous_ofValuation_of` is correspondingly one-directional. Quantifying over the
attained values instead makes `Valuation.IsEquiv.isContinuous_iff` immediate.
`Valuation.IsContinuous.eventually_eq` is the filter form of AINTLIB's
`Valuation.IsContinuous.setOf_value_eq_mem_nhds`.
-/

public section

namespace Valuation

open Set Topology

variable {A : Type*} [Ring A] [TopologicalSpace A]
  {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
  {Γ₀' : Type*} [LinearOrderedCommMonoidWithZero Γ₀']

/-- **Continuity of a valuation, in attained-value form.** Every set `{a | v a < v b}` is open.

This is *not* literally Wedhorn's Definition 7.7, which quantifies over the whole value group
`Γ_v`: reaching a general element of `Γ_v`, being a ratio `v b / v c`, needs right multiplication
to be continuous, and this definition asks for no compatibility beyond a topology on `A`. Under
`[ContinuousConstSMul Aᵐᵒᵖ A]` the two coincide, which is what `isOpen_lt_div` proves.

Quantifying over attained values rather than over the codomain `Γ₀` is deliberate — see the
module docstring for why the `Γ₀` form is a different, and equivalence-class-dependent,
condition. The `b` with `v b = 0` cost nothing, the set then being empty. -/
def IsContinuous (v : Valuation A Γ₀) : Prop :=
  ∀ b : A, IsOpen {a : A | v a < v b}

/-- Continuity, unfolded to the family of open sets defining it. -/
-- Not a wrapper: `IsContinuous` is not `@[expose]`, so a downstream module cannot unfold it and
-- `simp [IsContinuous]` fails there; rewriting through this lemma is the only route to the
-- quantifier from outside this file.
@[simp]
theorem isContinuous_def {v : Valuation A Γ₀} :
    v.IsContinuous ↔ ∀ b : A, IsOpen {a : A | v a < v b} := Iff.rfl

/-- The `b` in the support may be dropped from the quantifier, contributing as they do only the
empty set. -/
theorem isContinuous_iff_forall_ne_zero (v : Valuation A Γ₀) :
    v.IsContinuous ↔ ∀ b : A, v b ≠ 0 → IsOpen {a : A | v a < v b} :=
  ⟨fun h b _ ↦ h b, fun h b ↦ (eq_or_ne (v b) 0).elim (fun hb ↦ by simp [hb]) (h b)⟩

/-- Openness of `{a | v a < γ}` for every `γ` of the codomain is a sufficient — in general
strictly stronger — condition for continuity. -/
theorem isContinuous_of_forall_isOpen_lt {v : Valuation A Γ₀}
    (h : ∀ γ : Γ₀, IsOpen {a : A | v a < γ}) : v.IsContinuous := fun b ↦ h (v b)

/-- **Continuity is an invariant of the equivalence class.** Equivalent valuations compare the
same pairs of elements, so the sets `{a | v a < v b}` cutting out continuity are not merely
matched up but literally the same sets. This is what lets continuity be imposed on a point of
the valuation spectrum. -/
theorem IsEquiv.isContinuous_iff {v : Valuation A Γ₀} {w : Valuation A Γ₀'}
    (h : v.IsEquiv w) : v.IsContinuous ↔ w.IsContinuous :=
  forall_congr' fun _ ↦ iff_of_eq (congrArg IsOpen (Set.ext fun _ ↦ h.lt_iff_lt))

/-- **Wedhorn Remark 7.8(2).** Every valuation on a discrete topological ring is continuous. -/
theorem isContinuous_of_discreteTopology [DiscreteTopology A] (v : Valuation A Γ₀) :
    v.IsContinuous := fun _ ↦ isOpen_discrete _

/-- **Attained superlevel sets of a continuous valuation are closed.** For every `b : A`, the set
`{a | v b ≤ v a}` is the complement of the defining open `{a | v a < v b}`, so no compatibility
between the topology and the ring operations is required. -/
theorem IsContinuous.isClosed_ge {v : Valuation A Γ₀} (hv : v.IsContinuous) (b : A) :
    IsClosed {a : A | v b ≤ v a} := by
  have hcompl : ({a : A | v a < v b} : Set A)ᶜ = {a : A | v b ≤ v a} := by
    ext a
    simp
  exact hcompl ▸ (hv b).isClosed_compl

/-- For a continuous valuation `v` on a ring with separately continuous addition, the valuation ball
`{y | v (y - a) < v b}` is a neighborhood of `a` whenever `v b ≠ 0`. -/
theorem IsContinuous.sub_lt_mem_nhds [SeparatelyContinuousAdd A] {v : Valuation A Γ₀}
    (hv : v.IsContinuous) (a : A) {b : A} (hb : v b ≠ 0) : {y : A | v (y - a) < v b} ∈ 𝓝 a := by
  have hcont : Continuous fun y : A ↦ y - a := by
    simpa only [sub_eq_add_neg] using continuous_add_const (-a)
  refine ((hv b).preimage hcont).mem_nhds ?_
  simpa using pos_iff_ne_zero.mpr hb

/-- **Continuity under refinement.** If `w` is continuous, vanishes only where `v` does, and
`w a < w b` forces `v a < v b`, then `v` is continuous: around each `x` with `v x < v b`, the
`w`-ball `{y | w (y - x) < w b}` stays inside `{y | v y < v b}`. This is how valuations refining a
continuous one, such as the refined points of a disc beside its Gauss points, inherit
continuity. -/
theorem IsContinuous.of_lt_imp_lt [SeparatelyContinuousAdd A] {v : Valuation A Γ₀}
    {w : Valuation A Γ₀'} (hw : w.IsContinuous) (h0 : ∀ b, w b = 0 → v b = 0)
    (h : ∀ a b, w a < w b → v a < v b) : v.IsContinuous := by
  refine (isContinuous_iff_forall_ne_zero v).mpr fun b hb ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  filter_upwards [hw.sub_lt_mem_nhds x fun hwb ↦ hb (h0 b hwb)] with y hy
  calc v y = v ((y - x) + x) := by rw [sub_add_cancel]
    _ ≤ max (v (y - x)) (v x) := v.map_add _ _
    _ < v b := max_lt (h _ _ hy) hx

/-- **A continuous valuation is locally constant off its support.** Every point near `x` has
value `v x`, as soon as `v x ≠ 0`. Mathlib's `Valued.locally_const` is the special case in which
`A` carries the topology defined by `v`. -/
theorem IsContinuous.eventually_eq [SeparatelyContinuousAdd A] {v : Valuation A Γ₀}
    (hv : v.IsContinuous) {x : A} (hx : v x ≠ 0) : ∀ᶠ y in 𝓝 x, v y = v x :=
  Filter.mem_of_superset (hv.sub_lt_mem_nhds x hx) fun _ ↦ v.map_eq_of_sub_lt

/-- **Continuity, tested against a basis of neighbourhoods of `0`.** If the sets `s i` with
`p i` form a basis of neighbourhoods of `0`, a valuation `v` is continuous exactly when every set
`{a | v a < v b}` with `v b ≠ 0` contains some basic set `s i`: such a set is an additive subgroup
(`Valuation.ltAddSubgroupOfNeZero`), so it is open as soon as it is a neighbourhood of `0`. -/
theorem isContinuous_iff_of_hasBasis_nhds_zero [SeparatelyContinuousAdd A]
    {v : Valuation A Γ₀} {ι : Sort*} {p : ι → Prop} {s : ι → Set A}
    (h : (𝓝 (0 : A)).HasBasis p s) :
    v.IsContinuous ↔ ∀ b : A, v b ≠ 0 → ∃ i, p i ∧ s i ⊆ {a : A | v a < v b} := by
  rw [isContinuous_iff_forall_ne_zero]
  refine forall₂_congr fun b hb ↦ ?_
  rw [← h.mem_iff, ← coe_ltAddSubgroupOfNeZero hb]
  exact ⟨fun ho ↦ ho.mem_nhds (by simpa using pos_iff_ne_zero.mpr hb),
    AddSubgroup.isOpen_of_mem_nhds _⟩

/-- **The forward implication of Wedhorn Remark 7.8(3), at a nonzero attained value.** If `v` is
continuous and `v b ≠ 0`, the non-strict set `{a | v a ≤ v b}` is open: it is a union of translates
of the open `{a | v a < v b}`, since adding an element of value `< v b` to one of value `≤ v b`
keeps the value `≤ v b`. For an arbitrary element of the value group — which need not be attained —
see `isOpen_le_div`. -/
theorem IsContinuous.isOpen_le [SeparatelyContinuousAdd A] {v : Valuation A Γ₀}
    (hv : v.IsContinuous) {b : A} (hb : v b ≠ 0) : IsOpen {a : A | v a ≤ v b} := by
  refine isOpen_iff_mem_nhds.mpr fun a ha ↦ ?_
  filter_upwards [hv.sub_lt_mem_nhds a hb] with y hy
  simpa using v.map_add_le hy.le ha

/-- **Strict superlevel sets `{a | γ < v a}` are open for every `γ : Γ₀`**, whether or not `γ` lies
in the value group: `γ < v x` forces `v x ≠ 0`, and off its support `v` is locally constant
(`IsContinuous.eventually_eq`). -/
theorem IsContinuous.isOpen_gt [SeparatelyContinuousAdd A] {v : Valuation A Γ₀}
    (hv : v.IsContinuous) (γ : Γ₀) : IsOpen {a : A | γ < v a} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  have hx0 : v x ≠ 0 := ne_of_gt (zero_le.trans_lt hx)
  filter_upwards [hv.eventually_eq hx0] with y hy
  exact hy.symm ▸ hx

/-- **Closed balls `{a | v a ≤ γ}` are closed for every `γ : Γ₀`.** For `γ = 0` this recovers
closedness of the support (`IsContinuous.isClosed_supp`, without needing commutativity of `A`). -/
theorem IsContinuous.isClosed_le [SeparatelyContinuousAdd A] {v : Valuation A Γ₀}
    (hv : v.IsContinuous) (γ : Γ₀) : IsClosed {a : A | v a ≤ γ} := by
  have hcompl : ({a : A | γ < v a} : Set A)ᶜ = {a : A | v a ≤ γ} := by
    ext a
    simp
  exact hcompl ▸ (hv.isOpen_gt γ).isClosed_compl

/-- **Continuous valuations are determined on a dense subset.** Two continuous valuations with
the same zeros that compare the elements of a dense subset `s` in the same way are equivalent. -/
theorem IsContinuous.isEquiv_of_dense [SeparatelyContinuousAdd A] {v : Valuation A Γ₀}
    {w : Valuation A Γ₀'} (hv : v.IsContinuous) (hw : w.IsContinuous)
    (hvw : ∀ a, v a = 0 ↔ w a = 0) {s : Set A} (hs : Dense s)
    (h : ∀ a ∈ s, ∀ b ∈ s, v a ≤ v b ↔ w a ≤ w b) : v.IsEquiv w := by
  -- off the support both valuations are locally constant (`IsContinuous.eventually_eq`), so some
  -- element of `s` has the same value under both
  have approx (a : A) (ha : v a ≠ 0) : ∃ a' ∈ s, v a' = v a ∧ w a' = w a := by
    obtain ⟨a', ⟨hva, hwa⟩, ha's⟩ := mem_closure_iff_nhds.mp (hs a) _
      ((hv.eventually_eq ha).and (hw.eventually_eq ((hvw a).not.mp ha)))
    exact ⟨a', ha's, hva, hwa⟩
  intro a b
  rcases eq_or_ne (v a) 0 with ha | ha
  · simp [ha, (hvw a).mp ha]
  rcases eq_or_ne (v b) 0 with hb | hb
  · simp [hb, (hvw b).mp hb, ha, (hvw a).not.mp ha]
  obtain ⟨a', ha', hva, hwa⟩ := approx a ha
  obtain ⟨b', hb', hvb, hwb⟩ := approx b hb
  rw [← hva, ← hwa, ← hvb, ← hwb]
  exact h a' ha' b' hb'

/-- **Wedhorn Remark 7.9.** Continuity is inherited along a continuous ring homomorphism. No
compatibility between the topology and the ring operations is needed on either side: because the
quantifier runs over attained values, and `v.comap φ` attains exactly the `v (φ b)`, the sets
cutting out continuity of `v.comap φ` are literally the `φ`-preimages of those cutting out
continuity of `v`. -/
theorem IsContinuous.comap {B : Type*} [Ring B] [TopologicalSpace B] {φ : B →+* A}
    (hφ : Continuous φ) {v : Valuation A Γ₀} (hv : v.IsContinuous) : (v.comap φ).IsContinuous :=
  fun b ↦ (hv (φ b)).preimage hφ

section CommRing

variable {R : Type*} [CommRing R] [TopologicalSpace R] [SeparatelyContinuousAdd R]

/-- **The support of a continuous valuation is closed.** Off the support a continuous valuation is
locally constant (`IsContinuous.eventually_eq`), so the complement of the support is open. Only
separate continuity of addition is required, and the value monoid need not be a group. -/
theorem IsContinuous.isClosed_supp {v : Valuation R Γ₀} (hv : v.IsContinuous) :
    IsClosed (v.supp : Set R) := by
  refine isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  rw [mem_compl_iff, SetLike.mem_coe, mem_supp_iff] at hx
  filter_upwards [hv.eventually_eq hx] with y hy
  simpa [hy] using hx

/-- **A valuation with open support is continuous.** For `v b ≠ 0` the set `{a | v a < v b}` is an
additive subgroup containing the support, so it is open as soon as the support is. -/
theorem isContinuous_of_isOpen_supp {v : Valuation R Γ₀} (hv : IsOpen (v.supp : Set R)) :
    v.IsContinuous := by
  rw [isContinuous_iff_forall_ne_zero]
  intro b hb
  rw [← coe_ltAddSubgroupOfNeZero hb]
  refine AddSubgroup.isOpen_mono (H₁ := v.supp.toAddSubgroup) (fun a ha ↦ ?_) hv
  rw [mem_ltAddSubgroupOfNeZero, (mem_supp_iff v a).mp ha]
  exact pos_iff_ne_zero.mpr hb

end CommRing

/-! ### Results needing a value **group**

Two things need inverses on the codomain: writing a ratio `v b / v c`, which is how Wedhorn's
quantifier over `Γ_v` is expressed, and Mathlib's `WithZeroTopology`, whose instance is stated on
a `LinearOrderedCommGroupWithZero`. The five results below need one or the other; everything
above works over the monoid.
-/

section ValueGroup

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Wedhorn's quantifier in full.** Every element of the value group `Γ_v` is a ratio
`v b / v c` with `c` outside the support, and continuity makes `{a | v a < v b / v c}` open for
all of them. -/
theorem IsContinuous.isOpen_lt_div [ContinuousConstSMul Aᵐᵒᵖ A] {v : Valuation A Γ₀}
    (hv : v.IsContinuous)
    (b : A) {c : A} (hc : v c ≠ 0) : IsOpen {a : A | v a < v b / v c} := by
  -- the set is the preimage of `{x | v x < v b}` under multiplication by `c` on the right
  simpa [lt_div_iff₀ (pos_iff_ne_zero.mpr hc)] using
    (hv b).preimage (continuous_const_smul (MulOpposite.op c))

/-- **Wedhorn's quantifier in full, as an equivalence.** Continuity is exactly openness of
`{a | v a < v b / v c}` for every ratio, i.e. for every element of the value group `Γ_v` — which
is Definition 7.7 verbatim. The reverse direction is the case `c = 1`, so this is the named
introduction rule for continuity that `isOpen_lt_div` alone does not provide. -/
theorem isContinuous_iff_forall_isOpen_lt_div [ContinuousConstSMul Aᵐᵒᵖ A]
    {v : Valuation A Γ₀} :
    v.IsContinuous ↔ ∀ b c : A, v c ≠ 0 → IsOpen {a : A | v a < v b / v c} := by
  refine ⟨fun hv b _ hc ↦ hv.isOpen_lt_div b hc, fun h b ↦ ?_⟩
  simpa only [map_one, div_one] using h b 1 (by simp)

/-- **The forward implication of Wedhorn Remark 7.8(3).** If `v` is continuous, then `{a | v a ≤ γ}`
is open for every `γ` of the value group, a general element of which is a ratio `v b / v c` rather
than an attained value. As in `isOpen_lt_div` the set is the preimage of the attained-value one
under multiplication by `c`.

Remark 7.8(3) states an equivalence, and prints `≥` where its argument uses `≤`. The converse is
not proved here, and it needs a nontrivial value group: for the trivial valuation on `ℚ` with its
usual topology the only such set is all of `ℚ`, which is open, while `{a | v a < 1}` is `{0}`,
which is not. -/
theorem IsContinuous.isOpen_le_div [SeparatelyContinuousAdd A] [ContinuousConstSMul Aᵐᵒᵖ A]
    {v : Valuation A Γ₀} (hv : v.IsContinuous) {b c : A} (hb : v b ≠ 0) (hc : v c ≠ 0) :
    IsOpen {a : A | v a ≤ v b / v c} := by
  simpa [le_div_iff₀ (pos_iff_ne_zero.mpr hc)] using
    (hv.isOpen_le hb).preimage (continuous_const_smul (MulOpposite.op c))

open scoped WithZeroTopology in
/-- Ordinary continuity into `WithZeroTopology` implies continuity in the sense of Definition
7.7: `Iio γ` is open, so each defining set is a preimage of an open set. This is the easy half of
`isContinuous_iff_continuous`, split off because that equivalence's separate-continuity and
coinitiality hypotheses are irrelevant to this direction — no compatibility with the ring
operations is needed at all. It sits in this section only because naming `WithZeroTopology`
requires the codomain to be a group. -/
theorem isContinuous_of_continuous {v : Valuation A Γ₀} (hv : Continuous v) : v.IsContinuous :=
  isContinuous_of_forall_isOpen_lt fun _ ↦ hv.isOpen_preimage _ WithZeroTopology.isOpen_Iio

open scoped WithZeroTopology in
/-- **Wedhorn Remark 7.8(1).** Continuity in the sense of Definition 7.7 is ordinary continuity
of `v : A → Γ₀` for the topology of Wedhorn's Remark 1.17 — Mathlib's `WithZeroTopology` — as
soon as the nonzero attained ratios `v b / v c` are **coinitial** among the nonzero elements of
`Γ₀`, which is the hypothesis `hΓ`.

Coinitiality, not exact representation, is what the proof needs: below any `γ ≠ 0` it has to find
*some* basic ratio ball, not the ball of radius exactly `γ`. It holds in particular whenever the
codomain is no larger than `Γ_v ∪ {0}`, which is Wedhorn's setting.

`hΓ` is not decoration: without it only the reverse implication survives, and the module
docstring's `ℤ_p` valuation is a witness — its nonzero attained ratios all exceed `(1/2, 1)`. -/
theorem isContinuous_iff_continuous [SeparatelyContinuousAdd A] [ContinuousConstSMul Aᵐᵒᵖ A]
    {v : Valuation A Γ₀}
    (hΓ : ∀ γ : Γ₀, γ ≠ 0 → ∃ b c : A, v b ≠ 0 ∧ v c ≠ 0 ∧ v b / v c ≤ γ) :
    v.IsContinuous ↔ Continuous v := by
  refine ⟨fun hv ↦ continuous_iff_continuousAt.mpr fun a ↦ ?_, isContinuous_of_continuous⟩
  rcases eq_or_ne (v a) 0 with ha | ha
  · -- at a point of the support, a ratio ball sitting below `γ` is already a neighbourhood
    rw [ContinuousAt, ha, WithZeroTopology.tendsto_zero]
    intro γ hγ
    obtain ⟨b, c, hb, hc, hle⟩ := hΓ γ hγ
    have hpos : (0 : Γ₀) < v b / v c := pos_iff_ne_zero.mpr (div_ne_zero hb hc)
    filter_upwards [(hv.isOpen_lt_div b hc).mem_nhds (by simpa [ha] using hpos)] with x hx
    exact hx.trans_le hle
  · -- off the support `v` is locally constant, by the strict triangle equality
    rw [ContinuousAt, WithZeroTopology.tendsto_of_ne_zero ha]
    exact hv.eventually_eq ha

end ValueGroup

end Valuation
