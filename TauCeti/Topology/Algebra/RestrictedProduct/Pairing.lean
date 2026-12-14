/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Module.ZMod.Dual

/-!
# Sums of pairings over a restricted product

Let `e i : M i →+ N i →+ P` be biadditive pairings of additive commutative monoids into a common
additive commutative monoid `P`, and let `A i ≤ M i` and `B i ≤ N i` be additive submonoids (or
any subobjects closed under addition and containing zero) that are orthogonal under `e i` for all
but finitely many `i`. For `x` in the restricted product `Πʳ i, [M i, A i]` and `y` in
`Πʳ i, [N i, B i]`, only finitely many of the terms `e i (x i) (y i)` are nonzero, and their sum

`AddMonoidHom.restrictedProductPairing e h x y = ∑ᶠ i, e i (x i) (y i)`

is a biadditive pairing of the two restricted products. This is the shape of the global pairing
of Poitou–Tate duality: the restricted product of the local cohomology groups `H¹(K_v, M)`
relative to the unramified classes is paired with the one for the dual module by summing the
local Tate pairings over all places.

The restricted pairing inherits nondegeneracy from its factors
(`AddMonoidHom.restrictedProductPairing_injective` and
`AddMonoidHom.restrictedProductPairing_flip_injective`), since pairing against an element
supported at one index recovers the local pairing there
(`AddMonoidHom.restrictedProductPairing_single_right`). If at every index `A' i` is the exact
annihilator of `B' i`, then the subgroup of elements with every coordinate in `A' i` is the exact
annihilator of the subgroup of elements with every coordinate in `B' i`
(`AddMonoidHom.integralAddSubgroupOf_eq_ker_compl₂_restrictedProductPairing_subtype`).

This is the restricted-product analogue of `AddMonoidHom.piPairing`, the sum of pairings over a
finite product.

With the restricted-product topologies, the pairing represents continuous characters with values
in a discrete group `P`, and identifies closed subgroups with their double annihilators. Pairing
with a fixed element is continuous when the local pairings are
(`AddMonoidHom.continuous_restrictedProductPairing_apply`). Conversely, if every local pairing
`e i : M i →+ (N i →+ P)` is surjective and `A i` contains the annihilator of `B i` at almost
every index, every continuous homomorphism `Πʳ i, [N i, B i] →+ P` is pairing with an element of
`Πʳ i, [M i, A i]` (`AddMonoidHom.exists_restrictedProductPairing_eq_of_continuous`). A continuous
homomorphism kills a neighbourhood of `0`, hence every element that is integral everywhere and
vanishes on some finite set of indices; its local components therefore annihilate `B i` at almost
every index. For `P = ℤ/n`, discrete `M i` killed by `n` and the dual hypotheses, homomorphisms to
`ℤ/n` separate the points of the quotient by a closed subgroup `H` plus a small open subgroup, so
`H` is the annihilator of its annihilator
(`AddMonoidHom.mem_of_forall_restrictedProductPairing_eq_zero`).

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, §4.
-/

public section

open Filter TauCeti
open scoped RestrictedProduct

namespace AddMonoidHom

variable {ι : Type*} {M N : ι → Type*} {P : Type*} [AddCommMonoid P]

section AddCommMonoid

variable [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)] (e : ∀ i, M i →+ N i →+ P)
  {S T : ι → Type*} [∀ i, SetLike (S i) (M i)] [∀ i, AddSubmonoidClass (S i) (M i)]
  [∀ i, SetLike (T i) (N i)] [∀ i, AddSubmonoidClass (T i) (N i)] {A : ∀ i, S i} {B : ∀ i, T i}
  (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, ∀ y ∈ B i, e i x y = 0)

omit [∀ i, AddSubmonoidClass (S i) (M i)] [∀ i, AddSubmonoidClass (T i) (N i)] in
include h in
/-- For `x` and `y` in the two restricted products, only finitely many of the local pairings
`e i (x i) (y i)` are nonzero. -/
private theorem finite_support_apply_apply (x : Πʳ i, [M i, (A i : Set (M i))])
    (y : Πʳ i, [N i, (B i : Set (N i))]) :
    (Function.support fun i ↦ e i (x i) (y i)).Finite := by
  refine (eventually_cofinite.mp ?_).subset fun i hi ↦ hi
  filter_upwards [x.eventually, y.eventually, h] with i hx hy hi
  exact hi _ hx _ hy

/-- The sum of the local pairings `e i` over a restricted product:
`restrictedProductPairing e h x y = ∑ᶠ i, e i (x i) (y i)`. The sum has finite support because
`A i` and `B i` are orthogonal at all but finitely many indices. -/
noncomputable def restrictedProductPairing :
    Πʳ i, [M i, (A i : Set (M i))] →+ Πʳ i, [N i, (B i : Set (N i))] →+ P :=
  { toFun x :=
      { toFun y := ∑ᶠ i, e i (x i) (y i)
        map_zero' := by simp only [RestrictedProduct.zero_apply, map_zero, finsum_zero]
        map_add' y y' := by
          simp only [RestrictedProduct.add_apply, map_add]
          exact finsum_add_distrib (finite_support_apply_apply e h x y)
            (finite_support_apply_apply e h x y') }
    map_zero' := by
      ext y
      simp only [RestrictedProduct.zero_apply, map_zero, zero_apply, finsum_zero, coe_mk,
        ZeroHom.coe_mk]
    map_add' x x' := by
      ext y
      simp only [RestrictedProduct.add_apply, map_add, add_apply, coe_mk, ZeroHom.coe_mk]
      exact finsum_add_distrib (finite_support_apply_apply e h x y)
        (finite_support_apply_apply e h x' y) }

/-- The restricted pairing is the finitely supported sum of the local pairings. -/
theorem restrictedProductPairing_apply (x : Πʳ i, [M i, (A i : Set (M i))])
    (y : Πʳ i, [N i, (B i : Set (N i))]) :
    restrictedProductPairing e h x y = ∑ᶠ i, e i (x i) (y i) :=
  (rfl)

/-- Pairing with an element supported at the index `i` is the local pairing at `i`. -/
@[simp]
theorem restrictedProductPairing_single_right [DecidableEq ι] (x : Πʳ i, [M i, (A i : Set (M i))])
    (i : ι) (y : N i) :
    restrictedProductPairing e h x (RestrictedProduct.single B i y) = e i (x i) y := by
  rw [restrictedProductPairing_apply, finsum_eq_single _ i fun j hj ↦ by
    rw [RestrictedProduct.single_eq_of_ne B y hj, map_zero], RestrictedProduct.single_eq_same]

/-- Pairing an element supported at the index `i` is the local pairing at `i`. -/
@[simp]
theorem restrictedProductPairing_single_left [DecidableEq ι] (i : ι) (x : M i)
    (y : Πʳ i, [N i, (B i : Set (N i))]) :
    restrictedProductPairing e h (RestrictedProduct.single A i x) y = e i x (y i) := by
  rw [restrictedProductPairing_apply, finsum_eq_single _ i fun j hj ↦ by
    rw [RestrictedProduct.single_eq_of_ne A x hj, map_zero, AddMonoidHom.zero_apply],
    RestrictedProduct.single_eq_same]

/-- **Left nondegeneracy.** If every local pairing is nondegenerate on the left, so is the
restricted pairing. -/
theorem restrictedProductPairing_injective (he : ∀ i, Function.Injective (e i)) :
    Function.Injective (restrictedProductPairing e h) := by
  classical
  intro x x' hx
  ext i
  refine he i (AddMonoidHom.ext fun y ↦ ?_)
  simpa only [restrictedProductPairing_single_right] using
    DFunLike.congr_fun hx (RestrictedProduct.single B i y)

/-- **Right nondegeneracy.** If every local pairing is nondegenerate on the right, so is the
restricted pairing. -/
theorem restrictedProductPairing_flip_injective (he : ∀ i, Function.Injective (e i).flip) :
    Function.Injective (restrictedProductPairing e h).flip := by
  classical
  intro y y' hy
  ext i
  refine he i (AddMonoidHom.ext fun x ↦ ?_)
  simpa only [flip_apply, restrictedProductPairing_single_left] using
    DFunLike.congr_fun hy (RestrictedProduct.single A i x)

/-- The restricted pairing with the factors exchanged is the restricted pairing of the flipped
local pairings. -/
theorem restrictedProductPairing_flip
    (h' : ∀ᶠ i in cofinite, ∀ y ∈ B i, ∀ x ∈ A i, (e i).flip y x = 0) :
    (restrictedProductPairing e h).flip = restrictedProductPairing (fun i ↦ (e i).flip) h' :=
  (rfl)

/-- **Pairing with a fixed element is continuous** on the restricted product, provided it is
continuous on every factor. -/
theorem continuous_restrictedProductPairing_apply [∀ i, TopologicalSpace (N i)]
    [TopologicalSpace P] [ContinuousAdd P] (hcont : ∀ i x, Continuous (e i x))
    (x : Πʳ i, [M i, (A i : Set (M i))]) :
    Continuous (restrictedProductPairing e h x) := by
  refine RestrictedProduct.continuous_dom.mpr fun U hU ↦ ?_
  classical
  -- Outside a finite set `T`, the coordinates of the stage lie in `B i`, those of `x` in `A i`,
  -- and the two reference families are orthogonal.
  have hcof : U ∈ (cofinite : Filter ι) := le_principal_iff.mp hU
  have hT : {i | i ∈ U ∧ x i ∈ A i ∧ ∀ a ∈ A i, ∀ b ∈ B i, e i a b = 0}ᶜ.Finite :=
    Filter.mem_cofinite.mp (Filter.Eventually.and hcof (x.eventually.and h))
  refine (continuous_finsetSum hT.toFinset fun i _ ↦ (hcont i (x i)).comp
    (RestrictedProduct.continuous_eval i)).congr fun y ↦ ?_
  rw [Function.comp_apply, restrictedProductPairing_apply]
  refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ hT.mem_toFinset.mpr fun hiT ↦ hi ?_).symm
  exact hiT.2.2 _ hiT.2.1 _ (eventually_principal.mp y.eventually i hiT.1)

end AddCommMonoid

section AddCommGroup

variable [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)] (e : ∀ i, M i →+ N i →+ P)
  {A : ∀ i, AddSubgroup (M i)} {B : ∀ i, AddSubgroup (N i)}
  (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, ∀ y ∈ B i, e i x y = 0)

/-- **Exact annihilators assemble.** If at every index `A' i` is the exact annihilator of `B' i`
under `e i`, then the elements of `Πʳ i, [M i, A i]` with every coordinate in `A' i` form the
exact annihilator of the elements of `Πʳ i, [N i, B i]` with every coordinate in `B' i`. -/
theorem integralAddSubgroupOf_eq_ker_compl₂_restrictedProductPairing_subtype
    {A' : ∀ i, AddSubgroup (M i)} {B' : ∀ i, AddSubgroup (N i)}
    (hA' : ∀ i, A' i = ((e i).compl₂ (B' i).subtype).ker) :
    integralAddSubgroupOf A A' =
      ((restrictedProductPairing e h).compl₂ (integralAddSubgroupOf B B').subtype).ker := by
  classical
  ext x
  simp only [mem_integralAddSubgroupOf, hA', mem_ker_compl₂_subtype_iff]
  refine ⟨fun hx y hy ↦ ?_, fun hx i y hy ↦ ?_⟩
  · rw [restrictedProductPairing_apply]
    exact finsum_eq_zero_of_forall_eq_zero fun i ↦ hx i (y i) (hy i)
  · refine (restrictedProductPairing_single_right e h x i y).symm.trans
      (hx (RestrictedProduct.single B i y) fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | hj
    · rwa [RestrictedProduct.single_eq_same]
    · rw [RestrictedProduct.single_eq_of_ne B y hj]
      exact zero_mem _

end AddCommGroup

section Topology

/-! ### Continuous characters and closed subgroups -/

open Topology

variable [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)] (e : ∀ i, M i →+ N i →+ P)
  {A : ∀ i, AddSubgroup (M i)} {B : ∀ i, AddSubgroup (N i)}
  (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, ∀ y ∈ B i, e i x y = 0)

/-- **Continuous characters of a restricted product.** Suppose that every homomorphism
`N i →+ P` is pairing with an element of `M i` (the local pairing `e i` is surjective), and that
at all but finitely many indices every element of `M i` orthogonal to `B i` lies in `A i`. Then
every continuous homomorphism from `Πʳ i, [N i, B i]` to a discrete group `P` is pairing with an
element of `Πʳ i, [M i, A i]`. -/
theorem exists_restrictedProductPairing_eq_of_continuous [∀ i, TopologicalSpace (N i)]
    [TopologicalSpace P] [DiscreteTopology P] (hsurj : ∀ i, Function.Surjective (e i))
    (hA : ∀ᶠ i in cofinite, ((e i).compl₂ (B i).subtype).ker ≤ A i)
    (χ : Πʳ i, [N i, (B i : Set (N i))] →+ P) (hχ : Continuous χ) :
    ∃ x : Πʳ i, [M i, (A i : Set (M i))], restrictedProductPairing e h x = χ := by
  classical
  -- `χ` kills the elements integral everywhere and vanishing on a finite set `S`.
  obtain ⟨S, hS⟩ := RestrictedProduct.exists_finset_forall_mem_of_mem_nhds_zero
    (((isOpen_discrete ({0} : Set P)).preimage hχ).mem_nhds (by simp) : χ ⁻¹' {0} ∈ 𝓝 0)
  -- the local components of `χ`
  choose x hx using fun i ↦ hsurj i (χ.comp (RestrictedProduct.singleAddMonoidHom B i))
  have hxA : ∀ᶠ i in cofinite, x i ∈ A i := by
    filter_upwards [hA, S.finite_toSet.compl_mem_cofinite] with i hAi hi
    refine hAi ((mem_ker_compl₂_subtype_iff _ _).mpr fun y hy ↦ ?_)
    rw [hx, AddMonoidHom.comp_apply, RestrictedProduct.singleAddMonoidHom_apply]
    refine hS _ (fun j ↦ ?_) fun j hj ↦ ?_
    · rcases eq_or_ne j i with rfl | hj
      · rwa [RestrictedProduct.single_eq_same]
      · rw [RestrictedProduct.single_eq_of_ne B y hj]
        exact zero_mem _
    · exact RestrictedProduct.single_eq_of_ne B y (ne_of_mem_of_not_mem hj hi)
  refine ⟨.mk x hxA, AddMonoidHom.ext fun y ↦ ?_⟩
  -- Split `y` into its coordinates on a finite set `T ⊇ S` and a remainder `z` killed by both
  -- sides: `χ` kills `z` by the choice of `S`, the pairing by orthogonality outside `T`.
  have hfin : {i | y i ∈ B i ∧ x i ∈ A i ∧ ∀ a ∈ A i, ∀ b ∈ B i, e i a b = 0}ᶜ.Finite :=
    Filter.mem_cofinite.mp (y.eventually.and (hxA.and h))
  set T := S ∪ hfin.toFinset
  have hT (i : ι) (hi : i ∉ T) : y i ∈ B i ∧ x i ∈ A i ∧ ∀ a ∈ A i, ∀ b ∈ B i, e i a b = 0 := by
    have hi' : i ∉ hfin.toFinset := fun h' ↦ hi (Finset.mem_union_right _ h')
    rwa [Set.Finite.mem_toFinset, Set.mem_compl_iff, not_not] at hi'
  set z := y - ∑ i ∈ T, RestrictedProduct.single B i (y i) with hz
  have hzi (i : ι) : z i = if i ∈ T then 0 else y i :=
    RestrictedProduct.sub_sum_single_apply y T i
  have hχz : χ z = 0 := hS z (fun i ↦ ?_) fun i hi ↦ ?_
  · have hpz : restrictedProductPairing e h (.mk x hxA) z = 0 := by
      rw [restrictedProductPairing_apply]
      refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
      rw [hzi]
      split_ifs with hi
      · exact map_zero _
      · exact (hT i hi).2.2 _ (hT i hi).2.1 _ (hT i hi).1
    rw [← add_sub_cancel (∑ i ∈ T, RestrictedProduct.single B i (y i)) y, ← hz, map_add, map_add,
      hχz, hpz, map_sum, map_sum]
    refine congrArg (· + 0) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [restrictedProductPairing_single_right, RestrictedProduct.mk_apply, hx i,
      AddMonoidHom.comp_apply, RestrictedProduct.singleAddMonoidHom_apply]
  · rw [hzi]
    split_ifs with hi
    · exact zero_mem _
    · exact (hT i hi).1
  · rw [hzi]
    exact ite_eq_left_iff.mpr fun h' ↦ (h' (Finset.mem_union_left _ hi)).elim

/-- **Double annihilators of closed subgroups.** Let `n ≠ 0`, and let `e i : M i →+ N i →+ ℤ/n`
be pairings of groups killed by `n`, with every `M i` discrete, such that every homomorphism
`M i →+ ℤ/n` is pairing with an element of `N i` and, at all but finitely many indices, every
element of `N i` orthogonal to `A i` lies in `B i`. Let `H` be a closed subgroup of
`Πʳ i, [M i, A i]`. Then an element orthogonal to every element of `Πʳ i, [N i, B i]` that is
orthogonal to `H` lies in `H`: the subgroup `H` is the annihilator of its annihilator. -/
theorem mem_of_forall_restrictedProductPairing_eq_zero {n : ℕ} [NeZero n]
    [∀ i, TopologicalSpace (M i)] [∀ i, DiscreteTopology (M i)]
    (e : ∀ i, M i →+ N i →+ ZMod n) (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, ∀ y ∈ B i, e i x y = 0)
    (hM : ∀ i (x : M i), n • x = 0) (hsurj : ∀ i, Function.Surjective (e i).flip)
    (hB : ∀ᶠ i in cofinite, ((e i).flip.compl₂ (A i).subtype).ker ≤ B i)
    {H : AddSubgroup (Πʳ i, [M i, (A i : Set (M i))])} (hH : IsClosed (SetLike.coe H))
    {x : Πʳ i, [M i, (A i : Set (M i))]}
    (hx : ∀ y, (∀ a ∈ H, restrictedProductPairing e h a y = 0) →
      restrictedProductPairing e h x y = 0) :
    x ∈ H := by
  have : Fact (∀ i, IsOpen (A i : Set (M i))) := ⟨fun _ ↦ isOpen_discrete _⟩
  by_contra hxH
  -- An open subgroup `V` with `x ∉ H ⊔ V`, since the closed subgroup `H` avoids a neighbourhood
  -- of `x`.
  obtain ⟨V, hVopen, hV⟩ := RestrictedProduct.exists_isOpen_addSubgroup_subset_of_mem_nhds_zero
    ((continuous_const_add x).continuousAt.preimage_mem_nhds
      (by simpa using hH.isOpen_compl.mem_nhds hxH) :
      (x + ·) ⁻¹' (H : Set (Πʳ i, [M i, (A i : Set (M i))]))ᶜ ∈ 𝓝 0)
  have hxV : x ∉ H ⊔ V := fun hmem ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hmem
    exact hV (neg_mem hb) (by simpa using ha)
  -- A homomorphism `χ` to `ℤ/n`, killing `H ⊔ V` but not `x`, is continuous since it kills `V`.
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero (n := n)
    (M := Πʳ i, [M i, (A i : Set (M i))] ⧸ (H ⊔ V)) (fun q ↦ by
      induction q using QuotientAddGroup.induction_on with | H z => ?_
      rw [← QuotientAddGroup.mk_nsmul]
      convert QuotientAddGroup.mk_zero (H ⊔ V)
      ext i
      exact hM i (z i))
    (a := (x : Πʳ i, [M i, (A i : Set (M i))] ⧸ (H ⊔ V)))
    (by rwa [ne_eq, QuotientAddGroup.eq_zero_iff])
  let χ := ψ.comp (QuotientAddGroup.mk' (H ⊔ V))
  have hχ : Continuous χ := by
    refine continuous_of_continuousAt_zero χ ?_
    rw [ContinuousAt, map_zero, nhds_discrete (ZMod n), tendsto_pure]
    filter_upwards [hVopen.mem_nhds (zero_mem V)] with z hz
    rw [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_sup_right hz), map_zero]
  -- `χ` is pairing with an element `y` orthogonal to `H`, so `χ x = 0`, a contradiction.
  obtain ⟨y, hy⟩ := exists_restrictedProductPairing_eq_of_continuous (fun i ↦ (e i).flip)
    (h.mono fun i hi y hy x hx ↦ hi x hx y hy) hsurj hB χ hχ
  rw [← restrictedProductPairing_flip e h] at hy
  refine hψ ?_
  have := hx y fun a ha ↦ by
    rw [← flip_apply, hy, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff a).mpr (AddSubgroup.mem_sup_left ha), map_zero]
  rwa [← flip_apply, hy] at this

end Topology

end AddMonoidHom
