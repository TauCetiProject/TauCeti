/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
import Mathlib.LinearAlgebra.DirectSum.Basis
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.LinearAlgebra.Matrix.Module.Submodule
import TauCeti.LinearAlgebra.Matrix.Residue.Basic
import TauCeti.RingTheory.Ideal.Operations.LinearMap

/-!
# Lattices stable under raising and lowering operators split into isotypic parts

Let `O` be a local ring with maximal ideal `𝔪` and `K` a commutative `O`-algebra, for example a
field. Let `V_λ` be `K`-modules with lowering operators `Fₖ` and raising operators `Eₖ`, and let
`H_λ` be `K`-modules, on which the operators do not act. We determine the `O`-submodules `L` of
`M = ⨁ V_λ ⊗ H_λ` that are stable under the operators and graded by weights.

The hypothesis on `V_λ` is that it has a basis `β_λ` like a crystal basis with a single highest
element. The members of `β_λ` have weights, and `Eₖ` changes the weights by a rule that depends only
on `k`. A distinguished member `u_λ` is the only one of its weight, and every member lies in the
`O`-span of the words in the `Fₖ` applied to `u_λ`. For every other member `b` there are `k` and
`b'` such that, among the members `c` with the weight of `b`, the coefficient of `Eₖ c` at `b'` is
`1` modulo `𝔪` for `c = b` and `0` modulo `𝔪` for `c ≠ b`. Every vector is killed by all long enough
words in the `Eₖ`. Finally, the weights of the `u_λ` for different `λ` are different.

Let `T_λ ⊆ H_λ` consist of the `h` with `u_λ ⊗ h ∈ L`. The main theorem says that an element of `M`
lies in `L` if and only if all its coefficients with respect to the `β_λ` lie in the `T_λ`. In
other words, `L = ⨁ L_λ ⊗ T_λ`, where `L_λ` is the `O`-span of `β_λ`. Neither the `H_λ` nor the
index set of the direct sum needs to be finite, and `L` needs to be neither free nor spanning.

For integrable modules over a quantized enveloping algebra, with `V_λ` the irreducible module of
highest weight `λ` and Kashiwara's operators as `Fₖ` and `Eₖ`, this is the main step in the
uniqueness of crystal bases.

## Main definitions

* `TauCeti.IsRaisingBasis`: the hypothesis on `β_λ`.
* `TauCeti.isotypicMap`: the operator on `⨁ V_λ ⊗ H_λ` given by operators on the `V_λ`.
* `TauCeti.isotypicCoord`: the coefficients in `H_λ` of an element of `⨁ V_λ ⊗ H_λ`.
* `TauCeti.isotypicIncl`: the inclusion `h ↦ c ⊗ h` of `H_λ` for a member `c` of `β_λ`.
* `TauCeti.isotypicWeightSpace`: the elements of a given weight.
* `TauCeti.multiplicityLattice`: the submodule `T_λ`.

## Main results

* `TauCeti.isotypicCoord_ext`: an element of `⨁ V_λ ⊗ H_λ` is determined by its coefficients.
* `TauCeti.iSup_wordKer_isotypicMap_eq_top`: locally nilpotent operators on the `V_λ` give locally
  nilpotent operators on `⨁ V_λ ⊗ H_λ`.
* `TauCeti.isotypicIncl_mem_isotypicWeightSpace`: the element `c ⊗ h` has the weight of `c`.
* `TauCeti.iSup_isotypicWeightSpace_eq_top`: the weight spaces generate `⨁ V_λ ⊗ H_λ`.
* `iSupIndep.apply_mem_iff_mem_isotypicWeightSpace`: if the weight spaces of `M` are independent and
  a linear equivalence `⨁ V_λ ⊗ H_λ ≃ M` maps every `c ⊗ h` into the space of the weight of `c`,
  then it identifies the weight spaces.
* `TauCeti.isotypicIncl_mem`: if `L` is stable under the `Fₖ`, and the members of `β_λ` lie in the
  `O`-span of the words in the `Fₖ` applied to `u_λ`, then `c ⊗ h` lies in `L` for all `h ∈ T_λ` and
  all members `c` of `β_λ`.
* `TauCeti.mem_of_forall_isotypicCoord_mem_multiplicityLattice`: under these assumptions for all
  `λ`, an element whose coefficients lie in the `T_λ` lies in `L`.
* `TauCeti.isotypicCoord_mem_of_forall_isotypicMap`: let `x` have weight `μ`, and let every member
  of `β_λ` of weight `μ` be detected modulo `𝔪` by some `Eₖ`. If the coefficients of all `Eₖ x` at
  `V_λ` lie in a submodule, so do those of `x`.
* `TauCeti.IsRaisingBasis.isotypicCoord_mem_of_wt_ne`: let `β_λ` be a raising basis, and let `x`
  have a weight other than that of `u_λ`. If the coefficients of all `Eₖ x` at `V_λ` lie in a
  submodule, so do those of `x`.
* `TauCeti.isotypicCoord_isotypicMap_sub_mem`: let `x` have weight `μ`, let its coefficients at
  `V_λ` lie in a submodule `T`, and let `I` be an ideal of `O`. If, among the members of `β_λ` of
  weight `μ`, a coefficient of an operator detects the member `c` modulo `I`, then this coefficient
  of the image of `x` is the coefficient of `x` at `c` modulo `I T`.
* `TauCeti.IsRaisingBasis.raising_apply_eq_zero`: if `K` has no zero divisors, then the raising
  operators kill the distinguished member of a raising basis.

In the following results the `β_λ` are raising bases, the weights of the `u_λ` are different, and
`L` is stable under the operators and is the sum of its weight parts.

* `TauCeti.mem_iff_forall_isotypicCoord_mem`: an element lies in `L` if and only if its
  coefficients lie in the `T_λ`.
* `TauCeti.mem_smul_iff_forall_isotypicCoord_mem`: for an ideal `I` of `O`, an element lies in `I L`
  if and only if its coefficients lie in the `I T_λ`.
* `TauCeti.span_range_isotypicIncl_eq`: if families `t_λ` generate the `T_λ`, then the `c ⊗ t_λ a`
  for `c` in `β_λ` generate `L`.
* `TauCeti.projective_multiplicityLattice`, `TauCeti.span_multiplicityLattice_eq_top`: if `L` is
  projective, so are the `T_λ`, and if `L` spans `M` over `K`, then `T_λ` spans `H_λ`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
-/

public section

open Module IsLocalRing DirectSum TensorProduct

namespace TauCeti

section Definitions

variable {Λ κ X K : Type*} [CommSemiring K] {V H : Λ → Type*}
  [∀ l, AddCommMonoid (V l)] [∀ l, Module K (V l)] [∀ l, AddCommMonoid (H l)] [∀ l, Module K (H l)]
  {ι : Λ → Type*}

/-- Operators on the spaces `V_λ` act on `⨁ V_λ ⊗ H_λ` through the left factors. -/
noncomputable def isotypicMap (H : Λ → Type*) [∀ l, AddCommMonoid (H l)] [∀ l, Module K (H l)]
    (g : ∀ l, End K (V l)) : End K (⨁ l, V l ⊗[K] H l) :=
  DirectSum.lmap fun l => (g l).rTensor (H l)

@[simp]
theorem isotypicMap_apply (g : ∀ l, End K (V l)) (x : ⨁ l, V l ⊗[K] H l) (l : Λ) :
    isotypicMap H g x l = (g l).rTensor (H l) (x l) := by
  rw [isotypicMap, DirectSum.lmap_apply]

@[simp]
theorem isotypicMap_one : isotypicMap H (fun l => (1 : End K (V l))) = 1 :=
  LinearMap.ext fun x => DFinsupp.ext fun l => by
    rw [isotypicMap_apply]
    -- `1` in the endomorphism ring is the identity map
    exact LinearMap.rTensor_id_apply (H l) (V l) (x l)

theorem isotypicMap_mul (g g' : ∀ l, End K (V l)) :
    isotypicMap H (fun l => g l * g' l) = isotypicMap H g * isotypicMap H g' :=
  LinearMap.ext fun x => DFinsupp.ext fun l => by
    simp only [mul_apply_eq_comp, isotypicMap_apply, LinearMap.rTensor_mul]

/-- A word in the operators on `⨁ V_λ ⊗ H_λ` is given by the words in the operators on the
`V_λ`. -/
theorem prod_map_isotypicMap (g : ∀ l, κ → End K (V l)) (w : List κ) :
    (w.map fun k => isotypicMap H fun l => g l k).prod =
      isotypicMap H fun l => (w.map (g l)).prod := by
  induction w with
  | nil => simp
  | cons k w ih => simp only [List.map_cons, List.prod_cons, ih, isotypicMap_mul]

@[simp]
theorem isotypicMap_lof_tmul [DecidableEq Λ] (g : ∀ l, End K (V l)) (l : Λ) (v : V l) (h : H l) :
    isotypicMap H g (lof K Λ (fun l => V l ⊗[K] H l) l (v ⊗ₜ h)) =
      lof K Λ (fun l => V l ⊗[K] H l) l (g l v ⊗ₜ h) := by
  rw [isotypicMap, DirectSum.lmap_lof, LinearMap.rTensor_tmul]

/-- Words in the operators act on `⨁ V_λ ⊗ H_λ` through the left factors. -/
theorem prod_isotypicMap_lof_tmul [DecidableEq Λ] (g : ∀ l, κ → End K (V l)) (w : List κ) (l : Λ)
    (v : V l) (h : H l) :
    (w.map fun k => isotypicMap H fun l => g l k).prod
        (lof K Λ (fun l => V l ⊗[K] H l) l (v ⊗ₜ h)) =
      lof K Λ (fun l => V l ⊗[K] H l) l ((w.map (g l)).prod v ⊗ₜ h) := by
  rw [prod_map_isotypicMap, isotypicMap_lof_tmul]

open scoped Classical in
/-- The coefficient in `H_λ` of an element of `⨁ V_λ ⊗ H_λ` at a member of a basis of `V_λ`. -/
noncomputable def isotypicCoord (β : ∀ l, Basis (ι l) K (V l)) (l : Λ) (j : ι l) :
    (⨁ l, V l ⊗[K] H l) →ₗ[K] H l :=
  FunLike.evalLinearMap K (ι l →₀ H l) j ∘ₗ (equivFinsuppOfBasisLeft (β l)).toLinearMap ∘ₗ
    DirectSum.component K Λ (fun l => V l ⊗[K] H l) l

theorem isotypicCoord_apply (β : ∀ l, Basis (ι l) K (V l)) (l : Λ) (j : ι l)
    (x : ⨁ l, V l ⊗[K] H l) :
    isotypicCoord β l j x = TensorProduct.lid K (H l) (((β l).coord j).rTensor (H l) (x l)) := by
  classical
  -- the left side is a coefficient of `equivFinsuppOfBasisLeft` by definition
  exact equivFinsuppOfBasisLeft_apply (β l) (x l) j

/-- The coefficients are those of Mathlib's `TensorProduct.equivFinsuppOfBasisLeft`. -/
theorem isotypicCoord_eq_equivFinsuppOfBasisLeft (β : ∀ l, Basis (ι l) K (V l)) (l : Λ)
    [DecidableEq (ι l)] (j : ι l) (x : ⨁ l, V l ⊗[K] H l) :
    isotypicCoord β l j x = equivFinsuppOfBasisLeft (β l) (x l) j := by
  rw [isotypicCoord_apply, equivFinsuppOfBasisLeft_apply]

@[simp]
theorem isotypicCoord_lof_tmul_self [DecidableEq Λ] (β : ∀ l, Basis (ι l) K (V l)) (l : Λ)
    (j : ι l) (v : V l) (h : H l) :
    isotypicCoord β l j (lof K Λ (fun l => V l ⊗[K] H l) l (v ⊗ₜ h)) = (β l).repr v j • h := by
  classical
  rw [isotypicCoord_eq_equivFinsuppOfBasisLeft, DirectSum.lof_eq_of, DirectSum.of_eq_same,
    equivFinsuppOfBasisLeft_apply_tmul_apply]

@[simp]
theorem isotypicCoord_lof_of_ne [DecidableEq Λ] (β : ∀ l, Basis (ι l) K (V l)) {l l' : Λ}
    (hl : l' ≠ l) (j : ι l) (z : V l' ⊗[K] H l') :
    isotypicCoord β l j (lof K Λ (fun l => V l ⊗[K] H l) l' z) = 0 := by
  simp [isotypicCoord_apply, DirectSum.lof_eq_of, DirectSum.of_apply, hl]

/-- The inclusion `h ↦ c ⊗ h` of `H_λ` in `⨁ V_λ ⊗ H_λ`, for a member `c` of a basis of `V_λ`. -/
noncomputable def isotypicIncl [DecidableEq Λ] (β : ∀ l, Basis (ι l) K (V l)) (l : Λ) (j : ι l) :
    H l →ₗ[K] ⨁ l, V l ⊗[K] H l :=
  lof K Λ (fun l => V l ⊗[K] H l) l ∘ₗ TensorProduct.mk K (V l) (H l) (β l j)

theorem isotypicIncl_apply [DecidableEq Λ] (β : ∀ l, Basis (ι l) K (V l)) (l : Λ) (j : ι l)
    (h : H l) : isotypicIncl β l j h = lof K Λ (fun l => V l ⊗[K] H l) l (β l j ⊗ₜ h) := by
  rw [isotypicIncl, LinearMap.comp_apply, TensorProduct.mk_apply]

/-- The coefficient of `c ⊗ h` at the member `c` is `h`. -/
@[simp]
theorem isotypicCoord_isotypicIncl_self [DecidableEq Λ] (β : ∀ l, Basis (ι l) K (V l)) (l : Λ)
    (j : ι l) (h : H l) : isotypicCoord β l j (isotypicIncl β l j h) = h := by
  rw [isotypicIncl_apply, isotypicCoord_lof_tmul_self, Basis.repr_self, Finsupp.single_eq_same,
    one_smul]

/-- The coefficients of `c ⊗ h` at the other members of the same basis vanish. -/
@[simp]
theorem isotypicCoord_isotypicIncl_of_ne [DecidableEq Λ] (β : ∀ l, Basis (ι l) K (V l)) {l : Λ}
    {j j' : ι l} (hj : j' ≠ j) (h : H l) : isotypicCoord β l j' (isotypicIncl β l j h) = 0 := by
  rw [isotypicIncl_apply, isotypicCoord_lof_tmul_self, Basis.repr_self,
    Finsupp.single_eq_of_ne hj, zero_smul]

/-- The coefficients of `c ⊗ h` at the members of the bases of the other `V_ν` vanish. -/
@[simp]
theorem isotypicCoord_isotypicIncl_of_index_ne [DecidableEq Λ] (β : ∀ l, Basis (ι l) K (V l))
    {l l' : Λ} (hl : l ≠ l') (j : ι l) (j' : ι l') (h : H l) :
    isotypicCoord β l' j' (isotypicIncl β l j h) = 0 := by
  rw [isotypicIncl_apply, isotypicCoord_lof_of_ne β hl]

/-- Operators act on `c ⊗ h`, for a member `c` of a basis of `V_λ`, through the left factor. -/
@[simp]
theorem isotypicMap_isotypicIncl [DecidableEq Λ] (g : ∀ l, End K (V l))
    (β : ∀ l, Basis (ι l) K (V l)) (l : Λ) (j : ι l) (h : H l) :
    isotypicMap H g (isotypicIncl β l j h) =
      lof K Λ (fun l => V l ⊗[K] H l) l (g l (β l j) ⊗ₜ h) := by
  rw [isotypicIncl_apply, isotypicMap_lof_tmul]

/-- An element of `⨁ V_λ ⊗ H_λ` is determined by its coefficients. -/
theorem isotypicCoord_ext (β : ∀ l, Basis (ι l) K (V l)) {x y : ⨁ l, V l ⊗[K] H l}
    (h : ∀ l j, isotypicCoord β l j x = isotypicCoord β l j y) : x = y := by
  classical
  refine DFinsupp.ext fun l => (equivFinsuppOfBasisLeft (β l)).injective (Finsupp.ext fun j => ?_)
  rw [← isotypicCoord_eq_equivFinsuppOfBasisLeft, ← isotypicCoord_eq_equivFinsuppOfBasisLeft]
  exact h l j

/-- An element of `⨁ V_λ ⊗ H_λ` has only finitely many nonzero coefficients at `V_λ`. -/
theorem finite_setOf_isotypicCoord_ne_zero (β : ∀ l, Basis (ι l) K (V l)) (l : Λ)
    (x : ⨁ l, V l ⊗[K] H l) : {j | isotypicCoord β l j x ≠ 0}.Finite := by
  classical
  simp only [isotypicCoord_eq_equivFinsuppOfBasisLeft]
  exact Finsupp.hasFiniteSupport _

/-- The part of `x` at `V_λ` as a sum over a finite set `s` outside which the coefficients of `x`
at `V_λ` vanish. -/
theorem component_eq_sum_tmul_isotypicCoord (β : ∀ l, Basis (ι l) K (V l)) {l : Λ}
    {s : Finset (ι l)} {x : ⨁ l, V l ⊗[K] H l} (hs : ∀ m ∉ s, isotypicCoord β l m x = 0) :
    x l = ∑ m ∈ s, β l m ⊗ₜ isotypicCoord β l m x := by
  classical
  simp only [isotypicCoord_eq_equivFinsuppOfBasisLeft] at hs ⊢
  have hsupp : (equivFinsuppOfBasisLeft (β l) (x l)).support ⊆ s :=
    Finset.coe_subset.mp (Finsupp.support_subset_iff.mpr fun m hm => hs m (by simpa using hm))
  rw [← Finsupp.sum_of_support_subset _ hsupp (fun m n => β l m ⊗ₜ n) (by simp),
    ← equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.symm_apply_apply]

/-- The elements of `⨁ V_λ ⊗ H_λ` of weight `μ`, for weights `wt` of the members of bases of the
`V_λ`: all coefficients at members of another weight vanish. -/
noncomputable def isotypicWeightSpace (H : Λ → Type*) [∀ l, AddCommMonoid (H l)]
    [∀ l, Module K (H l)] (β : ∀ l, Basis (ι l) K (V l)) (wt : ∀ l, ι l → X) (μ : X) :
    Submodule K (⨁ l, V l ⊗[K] H l) :=
  ⨅ (l) (j) (_ : wt l j ≠ μ), LinearMap.ker (isotypicCoord β l j)

@[simp]
theorem mem_isotypicWeightSpace_iff {β : ∀ l, Basis (ι l) K (V l)} {wt : ∀ l, ι l → X} {μ : X}
    {x : ⨁ l, V l ⊗[K] H l} : x ∈ isotypicWeightSpace H β wt μ ↔
      ∀ l j, wt l j ≠ μ → isotypicCoord β l j x = 0 := by
  simp [isotypicWeightSpace, Submodule.mem_iInf]

/-- The element `c ⊗ h` has the weight of the member `c` of the basis of `V_λ`. -/
theorem isotypicIncl_mem_isotypicWeightSpace [DecidableEq Λ] (β : ∀ l, Basis (ι l) K (V l))
    (wt : ∀ l, ι l → X) (l : Λ) (j : ι l) (h : H l) :
    isotypicIncl β l j h ∈ isotypicWeightSpace H β wt (wt l j) := by
  refine mem_isotypicWeightSpace_iff.mpr fun l' j' hj' => ?_
  rcases eq_or_ne l l' with rfl | hl
  · exact isotypicCoord_isotypicIncl_of_ne β (fun hjj => hj' (congrArg (wt l) hjj)) h
  · exact isotypicCoord_isotypicIncl_of_index_ne β hl j j' h

/-- An element of `⨁ V_λ ⊗ H_λ` lies in an additive submonoid if all its terms do. -/
theorem mem_of_forall_lof_tmul_isotypicCoord_mem [DecidableEq Λ] (β : ∀ l, Basis (ι l) K (V l))
    {A : AddSubmonoid (⨁ l, V l ⊗[K] H l)} {x : ⨁ l, V l ⊗[K] H l}
    (h : ∀ l j, lof K Λ (fun l => V l ⊗[K] H l) l (β l j ⊗ₜ isotypicCoord β l j x) ∈ A) :
    x ∈ A := by
  classical
  rw [← DirectSum.sum_support_of x]
  refine sum_mem fun l _ => ?_
  rw [← DirectSum.lof_eq_of K, component_eq_sum_tmul_isotypicCoord β
    (s := (finite_setOf_isotypicCoord_ne_zero β l x).toFinset) (fun m hm => by simpa using hm),
    map_sum]
  exact sum_mem fun j _ => h l j

/-- The weight spaces of `⨁ V_λ ⊗ H_λ` generate it, for any weights of the members of the bases. -/
@[simp]
theorem iSup_isotypicWeightSpace_eq_top (β : ∀ l, Basis (ι l) K (V l)) (wt : ∀ l, ι l → X) :
    ⨆ μ, isotypicWeightSpace H β wt μ = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.mpr fun x => mem_of_forall_lof_tmul_isotypicCoord_mem β
    (A := (⨆ μ, isotypicWeightSpace H β wt μ).toAddSubmonoid) fun l j => ?_
  rw [← isotypicIncl_apply]
  exact Submodule.mem_iSup_of_mem _ (isotypicIncl_mem_isotypicWeightSpace β wt l j _)

/-- The coefficients of the image of `x` under an operator, as sums over a finite set `s` outside
which the coefficients of `x` at `V_λ` vanish. -/
theorem isotypicCoord_isotypicMap {β : ∀ l, Basis (ι l) K (V l)} (g : ∀ l, End K (V l)) (l : Λ)
    (j : ι l) {s : Finset (ι l)} {x : ⨁ l, V l ⊗[K] H l}
    (hs : ∀ m ∉ s, isotypicCoord β l m x = 0) :
    isotypicCoord β l j (isotypicMap H g x) =
      ∑ m ∈ s, (β l).repr (g l (β l m)) j • isotypicCoord β l m x := by
  rw [isotypicCoord_apply, isotypicMap_apply, component_eq_sum_tmul_isotypicCoord β hs]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Basis.coord_apply]

/-- An operator that changes the weights of the bases of the `V_λ` by the rule `σ` maps elements of
weight `μ` to elements of weight `σ μ`. -/
theorem isotypicMap_mem_isotypicWeightSpace {β : ∀ l, Basis (ι l) K (V l)} {wt : ∀ l, ι l → X}
    {g : ∀ l, End K (V l)} {σ : X → X}
    (hg : ∀ l j m, (β l).repr (g l (β l j)) m ≠ 0 → wt l m = σ (wt l j)) {μ : X}
    {x : ⨁ l, V l ⊗[K] H l} (hx : x ∈ isotypicWeightSpace H β wt μ) :
    isotypicMap H g x ∈ isotypicWeightSpace H β wt (σ μ) := by
  rw [mem_isotypicWeightSpace_iff] at hx ⊢
  intro l j hj
  rw [isotypicCoord_isotypicMap (s := (finite_setOf_isotypicCoord_ne_zero β l x).toFinset) _ l j
    fun m hm => by simpa using hm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm : wt l m = μ := by_contra fun h0 => (by simpa using hm : _ ≠ _) (hx l m h0)
  rw [show (β l).repr (g l (β l m)) j = 0 from not_not.mp fun h0 =>
    hj (hm ▸ hg l m j h0), zero_smul]

/-- If a family of operators on every `V_λ` is locally nilpotent, then so is the family of operators
on `⨁ V_λ ⊗ H_λ`. -/
theorem iSup_wordKer_isotypicMap_eq_top {g : ∀ l, κ → End K (V l)}
    (hg : ∀ l, ⨆ d, End.wordKer (g l) d = ⊤) :
    ⨆ d, End.wordKer (fun k => isotypicMap H fun l => g l k) d = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | of l z =>
    -- `H_λ ⊗ V_λ → ⨁ V_λ ⊗ H_λ` intertwines the operators `1 ⊗ g` with those on the direct sum.
    let φ : H l ⊗[K] V l →ₗ[K] ⨁ l, V l ⊗[K] H l :=
      lof K Λ (fun l => V l ⊗[K] H l) l ∘ₗ (TensorProduct.comm K (H l) (V l)).toLinearMap
    have hφ (k : κ) : φ ∘ₗ (g l k).lTensor (H l) = isotypicMap H (fun l => g l k) ∘ₗ φ :=
      TensorProduct.ext' fun h v => by simp [φ]
    have hz : TensorProduct.comm K (V l) (H l) z ∈
        ⨆ d, End.wordKer (fun k => (g l k).lTensor (H l)) d := by
      rw [End.iSup_wordKer_lTensor_eq_top (H l) (hg l)]
      exact Submodule.mem_top
    have h := Submodule.mem_map_of_mem (f := φ) hz
    rw [Submodule.map_iSup] at h
    simpa [φ, DirectSum.lof_eq_of] using iSup_mono (End.map_wordKer_le hφ) h

end Definitions

/-- Let `e : ⨁ V_λ ⊗ H_λ ≃ M` map every `c ⊗ h`, for `c` in the basis of `V_λ`, into the subspace
`P_μ` of `M` for the weight `μ` of `c`. If the `P_μ` are independent, then `e` identifies the
elements of weight `μ` with `P_μ`. -/
theorem _root_.iSupIndep.apply_mem_iff_mem_isotypicWeightSpace {Λ X K : Type*} [CommRing K]
    [DecidableEq Λ]
    {V H : Λ → Type*} {ι : Λ → Type*} [∀ l, AddCommMonoid (V l)] [∀ l, Module K (V l)]
    [∀ l, AddCommMonoid (H l)] [∀ l, Module K (H l)] {β : ∀ l, Basis (ι l) K (V l)}
    {wt : ∀ l, ι l → X} {M : Type*} [AddCommGroup M] [Module K M] {P : X → Submodule K M}
    (hP : iSupIndep P) {e : (⨁ l, V l ⊗[K] H l) ≃ₗ[K] M}
    (he : ∀ l j h, e (isotypicIncl β l j h) ∈ P (wt l j)) {μ : X} {x : ⨁ l, V l ⊗[K] H l} :
    e x ∈ P μ ↔ x ∈ isotypicWeightSpace H β wt μ := by
  have hle (ν : X) : (isotypicWeightSpace H β wt ν).map e.toLinearMap ≤ P ν := by
    refine Submodule.map_le_iff_le_comap.mpr fun y hy => ?_
    refine mem_of_forall_lof_tmul_isotypicCoord_mem β
      (A := ((P ν).comap e.toLinearMap).toAddSubmonoid) fun l j => ?_
    rw [← isotypicIncl_apply]
    by_cases hν : wt l j = ν
    · exact hν ▸ he l j _
    · rw [mem_isotypicWeightSpace_iff.mp hy l j hν, map_zero]
      exact zero_mem _
  have htop : ⨆ ν, (isotypicWeightSpace H β wt ν).map e.toLinearMap = ⊤ := by
    rw [← Submodule.map_iSup, iSup_isotypicWeightSpace_eq_top, Submodule.map_top, LinearEquiv.range]
  rw [← congrFun ((hP.le_iff_eq_of_iSup_eq_top htop).mp hle) μ, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply]

section MultiplicityLattice

variable {Λ κ K O : Type*} [CommSemiring K] [CommSemiring O] [Algebra O K] {V H : Λ → Type*}
  {ι : Λ → Type*}
  [∀ l, AddCommMonoid (V l)] [∀ l, Module K (V l)] [∀ l, Module O (V l)]
  [∀ l, IsScalarTower O K (V l)]
  [∀ l, AddCommMonoid (H l)] [∀ l, Module K (H l)] [∀ l, Module O (H l)]
  [∀ l, IsScalarTower O K (H l)]
  {F : ∀ l, κ → End K (V l)} {β : ∀ l, Basis (ι l) K (V l)} {u : ∀ l, ι l}
  {L : Submodule O (⨁ l, V l ⊗[K] H l)}

/-- The submodule `T_λ` of the `h ∈ H_λ` with `u_λ ⊗ h ∈ L`. -/
noncomputable def multiplicityLattice [DecidableEq Λ] (β : ∀ l, Basis (ι l) K (V l))
    (u : ∀ l, ι l) (L : Submodule O (⨁ l, V l ⊗[K] H l)) (l : Λ) : Submodule O (H l) :=
  L.comap ((isotypicIncl β l (u l)).restrictScalars O)

@[simp]
theorem mem_multiplicityLattice_iff [DecidableEq Λ] {l : Λ} {h : H l} :
    h ∈ multiplicityLattice β u L l ↔
      lof K Λ (fun l => V l ⊗[K] H l) l (β l (u l) ⊗ₜ h) ∈ L := by
  rw [multiplicityLattice, Submodule.mem_comap, LinearMap.restrictScalars_apply, isotypicIncl_apply]

/-- For the distinguished member `u_λ` of the basis of `V_λ`, the element `u_λ ⊗ h` lies in `L` if
and only if `h` lies in `multiplicityLattice`. -/
theorem isotypicIncl_mem_iff [DecidableEq Λ] {l : Λ} {h : H l} :
    isotypicIncl β l (u l) h ∈ L ↔ h ∈ multiplicityLattice β u L l := by
  rw [mem_multiplicityLattice_iff, isotypicIncl_apply]

/-- Suppose that every member of `β_λ` lies in the `O`-span of the words in the `Fₖ` applied to
`u_λ`, and that `L` is stable under the `Fₖ`. Then `c ⊗ h` lies in `L` for every member `c` of `β_λ`
and every `h` in the submodule `T_λ = {h | u_λ ⊗ h ∈ L}`. -/
theorem isotypicIncl_mem [DecidableEq Λ] {l : Λ}
    (hβ : ∀ j, β l j ∈
      Submodule.span O (Set.range fun w : List κ => (w.map (F l)).prod (β l (u l))))
    (hF : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => F l k) x ∈ L) (j : ι l) {h : H l}
    (hh : h ∈ multiplicityLattice β u L l) : isotypicIncl β l j h ∈ L := by
  -- It suffices to treat `Fₖ₁ ⋯ Fₖₙ u_λ ⊗ h`.
  have hword (w : List κ) :
      lof K Λ (fun l => V l ⊗[K] H l) l ((w.map (F l)).prod (β l (u l)) ⊗ₜ h) ∈ L := by
    induction w with
    | nil => simpa using hh
    | cons k w ih => simpa [mul_apply_eq_comp] using hF k _ ih
  let φ : V l →ₗ[O] ⨁ l, V l ⊗[K] H l := ((lof K Λ (fun l => V l ⊗[K] H l) l ∘ₗ
    (TensorProduct.mk K (V l) (H l)).flip h)).restrictScalars O
  have hle : (Submodule.span O (Set.range fun w : List κ => (w.map (F l)).prod (β l (u l)))).map φ ≤
      L := (Submodule.map_span_le φ _ L).mpr (by
        rintro _ ⟨w, rfl⟩
        simpa [φ] using hword w)
  rw [isotypicIncl_apply]
  simpa [φ] using hle (Submodule.mem_map_of_mem (hβ j))

/-- Suppose that every member of `β_λ` lies in the `O`-span of the words in the `Fₖ` applied to
`u_λ`, and that `L` is stable under the `Fₖ`. Let `I` be an ideal of `O`. Then `c ⊗ h` lies in `I L`
for every member `c` of `β_λ` and every `h ∈ I T_λ`, where `T_λ = {h | u_λ ⊗ h ∈ L}`. -/
theorem isotypicIncl_mem_smul [DecidableEq Λ] {l : Λ}
    (hβ : ∀ j, β l j ∈
      Submodule.span O (Set.range fun w : List κ => (w.map (F l)).prod (β l (u l))))
    (hF : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => F l k) x ∈ L) (j : ι l) {I : Ideal O} {h : H l}
    (hh : h ∈ I • multiplicityLattice β u L l) : isotypicIncl β l j h ∈ I • L :=
  Submodule.map_mem_smul (fun _ ht => isotypicIncl_mem hβ hF j ht) hh

/-- Suppose that every member of `β_λ` lies in the `O`-span of the words in the `Fₖ` applied to
`u_λ`, and that `L` is stable under the `Fₖ`. If all coefficients of an element lie in the
submodules `T_λ = {h | u_λ ⊗ h ∈ L}`, then it lies in `L`. -/
theorem mem_of_forall_isotypicCoord_mem_multiplicityLattice [DecidableEq Λ]
    (hβ : ∀ l j, β l j ∈
      Submodule.span O (Set.range fun w : List κ => (w.map (F l)).prod (β l (u l))))
    (hF : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => F l k) x ∈ L) {x : ⨁ l, V l ⊗[K] H l}
    (hx : ∀ l j, isotypicCoord β l j x ∈ multiplicityLattice β u L l) : x ∈ L := by
  refine mem_of_forall_lof_tmul_isotypicCoord_mem β (A := L.toAddSubmonoid) fun l j => ?_
  rw [← isotypicIncl_apply]
  exact isotypicIncl_mem (hβ l) hF j (hx l j)

end MultiplicityLattice

section Lattice

variable {κ X K O : Type*} [CommRing K] [CommRing O] [IsLocalRing O] [Algebra O K]

/-- The condition on a basis `β` of `V` with a distinguished member `u`, for lowering operators `Fₖ`
and raising operators `Eₖ`. If `K` has no zero divisors, then the `Eₖ` kill `u`
(`TauCeti.IsRaisingBasis.raising_apply_eq_zero`). The members of `β` have weights `wt`, and `Eₖ`
maps weight `μ` to weight `shift k μ`. The example is a basis of the crystal lattice of the
irreducible module `V(λ)` that consists of weight vectors and lifts its crystal basis, for
Kashiwara's operators. -/
structure IsRaisingBasis (O : Type*) [CommRing O] [IsLocalRing O] [Algebra O K]
    {V ι : Type*} [AddCommGroup V] [Module K V] [Module O V] (F E : κ → End K V)
    (shift : κ → X → X) (β : Basis ι K V) (wt : ι → X) (u : ι) : Prop where
  /-- `u` is the only member of its weight. -/
  eq_of_wt_eq (j : ι) : wt j = wt u → j = u
  /-- The operator `Eₖ` changes weights by `shift k`. -/
  wt_eq_shift (k : κ) (j m : ι) : β.repr (E k (β j)) m ≠ 0 → wt m = shift k (wt j)
  /-- The raising operators are locally nilpotent: every vector is killed by all long enough words
  in them. -/
  iSup_wordKer_eq_top : ⨆ d, End.wordKer E d = ⊤
  /-- Every member of the basis lies in the `O`-span of the words in the lowering operators applied
  to `u`. -/
  mem_span (j : ι) : β j ∈ Submodule.span O (Set.range fun w : List κ => (w.map F).prod (β u))
  /-- Every other member `b` is detected modulo the maximal ideal `𝔪` of `O` by a coefficient of a
  raising operator: among the members of the weight of `b`, the coefficient is `1` modulo `𝔪` at `b`
  and `0` modulo `𝔪` at the others. -/
  exists_repr_eq_single_add (j : ι) : j ≠ u → ∃ k j', ∀ m, wt m = wt j →
    ∃ a ∈ maximalIdeal O, β.repr (E k (β m)) j' = Finsupp.single j (1 : K) m + algebraMap O K a

variable {Λ : Type*} {V H : Λ → Type*} {ι : Λ → Type*}
  [∀ l, AddCommGroup (V l)] [∀ l, Module K (V l)] [∀ l, Module O (V l)]
  [∀ l, IsScalarTower O K (V l)]
  [∀ l, AddCommGroup (H l)] [∀ l, Module K (H l)] [∀ l, Module O (H l)]
  [∀ l, IsScalarTower O K (H l)]
  {F E : ∀ l, κ → End K (V l)} {shift : κ → X → X} {β : ∀ l, Basis (ι l) K (V l)}
  {wt : ∀ l, ι l → X} {u : ∀ l, ι l}
  {L : Submodule O (⨁ l, V l ⊗[K] H l)}

omit [IsLocalRing O] [Algebra O K] [∀ l, Module O (V l)] [∀ l, IsScalarTower O K (V l)]
  [∀ l, IsScalarTower O K (H l)] in
/-- Let `c` be the only member of its weight in `β_λ`, let `x` be an element of that weight, and let
`h` be its coefficient at `c`. If the coefficients of `x` at the `V_ν` with `ν ≠ λ` lie in
submodules `T_ν`, then all coefficients of `x - c ⊗ h` lie in the `T_ν`. -/
theorem isotypicCoord_sub_isotypicIncl_mem [DecidableEq Λ] {T : ∀ l, Submodule O (H l)} {l : Λ}
    {i : ι l} (hi : ∀ j, wt l j = wt l i → j = i) {x : ⨁ l, V l ⊗[K] H l}
    (hx : x ∈ isotypicWeightSpace H β wt (wt l i))
    (hT : ∀ l', l ≠ l' → ∀ j, isotypicCoord β l' j x ∈ T l') (l' : Λ) (j' : ι l') :
    isotypicCoord β l' j' (x - isotypicIncl β l i (isotypicCoord β l i x)) ∈ T l' := by
  rw [map_sub]
  rcases eq_or_ne l l' with rfl | hl
  · rcases eq_or_ne j' i with rfl | hj
    · rw [isotypicCoord_isotypicIncl_self, sub_self]
      exact zero_mem _
    · rw [isotypicCoord_isotypicIncl_of_ne β hj, sub_zero,
        mem_isotypicWeightSpace_iff.mp hx l j' (mt (hi j') hj)]
      exact zero_mem _
  · rw [isotypicCoord_isotypicIncl_of_index_ne β hl, sub_zero]
    exact hT l' hl j'

omit [IsLocalRing O] [∀ l, Module O (V l)] [∀ l, IsScalarTower O K (V l)] in
/-- Let `I` be an ideal of `O`, and let `x` be an element of weight `μ` whose coefficients at `V_λ`
lie in an `O`-submodule `T` of `H_λ`. Suppose that, among the members of `β_λ` of weight `μ`, the
coefficient at `c'` of the image under an operator is `1` modulo `I` for the member `c` and `0`
modulo `I` for the others. Then the coefficient at `c'` of the image of `x` is the coefficient of
`x` at `c`, modulo `I T`. -/
theorem isotypicCoord_isotypicMap_sub_mem {I : Ideal O} {l : Λ} {T : Submodule O (H l)} {μ : X}
    {g : ∀ l, End K (V l)} {i j' : ι l}
    (hdet : ∀ m, wt l m = μ → ∃ a ∈ I,
      (β l).repr (g l (β l m)) j' = Finsupp.single i (1 : K) m + algebraMap O K a)
    {x : ⨁ l, V l ⊗[K] H l} (hx : x ∈ isotypicWeightSpace H β wt μ)
    (hT : ∀ j, isotypicCoord β l j x ∈ T) :
    isotypicCoord β l j' (isotypicMap H g x) - isotypicCoord β l i x ∈ I • T := by
  let s := (finite_setOf_isotypicCoord_ne_zero β l x).toFinset
  have hs (m) (hm : m ∉ s) : isotypicCoord β l m x = 0 := by simpa [s] using hm
  have hi : isotypicCoord β l i x =
      ∑ m ∈ s, Finsupp.single i (1 : K) m • isotypicCoord β l m x := by
    rw [Finset.sum_eq_single i (fun m _ hm => by rw [Finsupp.single_eq_of_ne hm, zero_smul])
      (fun hi => by rw [hs i hi, smul_zero]), Finsupp.single_eq_same, one_smul]
  rw [isotypicCoord_isotypicMap g l j' hs, hi, ← Finset.sum_sub_distrib]
  refine sum_mem fun m _ => ?_
  by_cases hm : wt l m = μ
  · obtain ⟨a, ha, h⟩ := hdet m hm
    rw [h, add_smul, add_sub_cancel_left, algebraMap_smul]
    exact Submodule.smul_mem_smul ha (hT m)
  · rw [mem_isotypicWeightSpace_iff.mp hx l m hm, smul_zero, smul_zero, sub_zero]
    exact zero_mem _

omit [∀ l, Module O (V l)] [∀ l, IsScalarTower O K (V l)] in
/-- Let `x` have weight `μ`, and suppose that every member of `β_λ` of weight `μ` is detected modulo
the maximal ideal `𝔪` of `O` by a coefficient of some `Eₖ`. If the coefficients of all `Eₖ x` at
`V_λ` lie in an `O`-submodule `T` of `H_λ`, then so do those of `x`. -/
theorem isotypicCoord_mem_of_forall_isotypicMap {l : Λ} {T : Submodule O (H l)} {μ : X}
    (hdet : ∀ i, wt l i = μ → ∃ k j', ∀ m, wt l m = μ → ∃ a ∈ maximalIdeal O,
      (β l).repr (E l k (β l m)) j' = Finsupp.single i (1 : K) m + algebraMap O K a)
    {x : ⨁ l, V l ⊗[K] H l} (hx : x ∈ isotypicWeightSpace H β wt μ)
    (hT : ∀ k j, isotypicCoord β l j (isotypicMap H (fun l => E l k) x) ∈ T) (j : ι l) :
    isotypicCoord β l j x ∈ T := by
  classical
  rw [mem_isotypicWeightSpace_iff] at hx
  by_cases hj : isotypicCoord β l j x = 0
  · rw [hj]; exact zero_mem _
  -- The nonzero coefficients satisfy a finite linear system whose matrix is `1` modulo `𝔪`.
  let s := (finite_setOf_isotypicCoord_ne_zero β l x).toFinset
  have hs {m : ι l} : m ∈ s ↔ isotypicCoord β l m x ≠ 0 := by simp [s]
  have hsμ {m : ι l} (hm : m ∈ s) : wt l m = μ := by_contra fun h0 => hs.mp hm (hx l m h0)
  have key (i : s) : ∃ k j', ∀ m : s, ∃ a ∈ maximalIdeal O,
      (β l).repr (E l k (β l m)) j' = Finsupp.single i.val (1 : K) m.val + algebraMap O K a := by
    obtain ⟨k, j', h⟩ := hdet i (hsμ i.property)
    exact ⟨k, j', fun m => h m (hsμ m.property)⟩
  choose k j' a ha hrepr using key
  refine Matrix.mem_of_forall_sum_smul_mem (N := T)
    (A := Matrix.of fun i m => (1 : Matrix s s O) i m + a i m)
    (Matrix.isUnit_det_of_forall_sub_one_apply_mem fun i m => ?_)
    (y := fun m : s => isotypicCoord β l m x) (fun i => ?_) ⟨j, hs.mpr hj⟩
  · simpa using ha i m
  · have h := hT (k i) (j' i)
    rw [isotypicCoord_isotypicMap (s := s) _ l (j' i) fun m hm => not_not.mp (mt hs.mpr hm),
      ← Finset.sum_coe_sort] at h
    convert h using 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hrepr i m, ← algebraMap_smul K, Matrix.of_apply, map_add, Matrix.one_apply]
    congr 2
    rcases eq_or_ne i m with rfl | him
    · simp
    · simp [him, Finsupp.single_eq_of_ne (Subtype.coe_injective.ne him.symm)]

omit [∀ l, IsScalarTower O K (V l)] in
/-- Let `β_λ` be a raising basis with distinguished member `u_λ`, and let `x` have a weight other
than that of `u_λ`. If the coefficients of all `Eₖ x` at `V_λ` lie in an `O`-submodule `T` of `H_λ`,
then so do those of `x`. -/
theorem IsRaisingBasis.isotypicCoord_mem_of_wt_ne {l : Λ}
    (hβ : IsRaisingBasis O (F l) (E l) shift (β l) (wt l) (u l)) {T : Submodule O (H l)} {μ : X}
    (hμ : wt l (u l) ≠ μ) {x : ⨁ l, V l ⊗[K] H l} (hx : x ∈ isotypicWeightSpace H β wt μ)
    (hT : ∀ k j, isotypicCoord β l j (isotypicMap H (fun l => E l k) x) ∈ T) (j : ι l) :
    isotypicCoord β l j x ∈ T := by
  refine isotypicCoord_mem_of_forall_isotypicMap (E := E) (fun i hi => ?_) hx hT j
  obtain ⟨k, j', h⟩ := hβ.exists_repr_eq_single_add i fun h => hμ (h ▸ hi)
  exact ⟨k, j', fun m hm => h m (hm.trans hi.symm)⟩

section Raising

variable (hβ : ∀ l, IsRaisingBasis O (F l) (E l) shift (β l) (wt l) (u l))
include hβ

/-- Under the hypotheses of `TauCeti.mem_iff_forall_isotypicCoord_mem` on the `β_λ`, for `L` stable
under the operators: the coefficients of an element of `L` of weight `μ` that is killed by all words
of length `n` in the raising operators lie in the `T_λ`. -/
private theorem isotypicCoord_mem_of_mem_wordKer [DecidableEq Λ]
    (hwt : Function.Injective fun l => wt l (u l))
    (hF : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => F l k) x ∈ L)
    (hE : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => E l k) x ∈ L) (n : ℕ) :
    ∀ μ, ∀ x ∈ L, x ∈ isotypicWeightSpace H β wt μ →
      x ∈ End.wordKer (fun k => isotypicMap H fun l => E l k) n →
      ∀ l j, isotypicCoord β l j x ∈ multiplicityLattice β u L l := by
  induction n with
  | zero =>
    intro μ x _ _ h0 l j
    rw [show x = 0 by simpa using h0, map_zero]
    exact zero_mem _
  | succ n ih =>
    intro μ x hxL hxμ h0 l j
    have hlow {l : Λ} (hl : wt l (u l) ≠ μ) (j : ι l) :
        isotypicCoord β l j x ∈ multiplicityLattice β u L l :=
      (hβ l).isotypicCoord_mem_of_wt_ne hl hxμ
        (fun k => ih _ _ (hE k x hxL)
          (isotypicMap_mem_isotypicWeightSpace (fun l => (hβ l).wt_eq_shift k) hxμ)
          ((End.mem_wordKer_succ _).mp h0 k) l) j
    by_cases hl : wt l (u l) = μ
    swap
    · exact hlow hl j
    subst hl
    by_cases hj : j = u l
    swap
    · rw [mem_isotypicWeightSpace_iff.mp hxμ l j (mt ((hβ l).eq_of_wt_eq j) hj)]
      exact zero_mem _
    subst hj
    -- Subtract from `x` the part at `u_λ`; the rest lies in `L` by the first case.
    have hrest : x - isotypicIncl β l (u l) (isotypicCoord β l (u l) x) ∈ L :=
      mem_of_forall_isotypicCoord_mem_multiplicityLattice (fun l => (hβ l).mem_span) hF <|
        isotypicCoord_sub_isotypicIncl_mem (hβ l).eq_of_wt_eq hxμ
          fun l' hne => hlow fun h => hne (hwt h.symm)
    refine isotypicIncl_mem_iff.mp ?_
    simpa only [sub_sub_cancel] using sub_mem hxL hrest

/-- **Stable lattices split into isotypic parts.** Suppose that every `V_λ` has a raising basis
`β_λ` (`TauCeti.IsRaisingBasis`) with distinguished member `u_λ`, and that the weights of the `u_λ`
for different `λ` are different. Let `L` be an `O`-submodule of `⨁ V_λ ⊗ H_λ` that is stable under
the raising and lowering operators and is the sum of its weight parts. Then an element lies in `L`
if and only if its coefficients with respect to the `β_λ` lie in the submodules
`T_λ = {h | u_λ ⊗ h ∈ L}`. -/
theorem mem_iff_forall_isotypicCoord_mem [DecidableEq Λ]
    (hwt : Function.Injective fun l => wt l (u l))
    (hF : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => F l k) x ∈ L)
    (hE : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => E l k) x ∈ L)
    (hL : L ≤ ⨆ μ, L ⊓ (isotypicWeightSpace H β wt μ).restrictScalars O)
    {x : ⨁ l, V l ⊗[K] H l} :
    x ∈ L ↔ ∀ l j, isotypicCoord β l j x ∈ multiplicityLattice β u L l := by
  refine ⟨fun hx l j => ?_,
    mem_of_forall_isotypicCoord_mem_multiplicityLattice (fun l => (hβ l).mem_span) hF⟩
  have hle : ⨆ μ, L ⊓ (isotypicWeightSpace H β wt μ).restrictScalars O ≤
      (multiplicityLattice β u L l).comap ((isotypicCoord β l j).restrictScalars O) :=
    iSup_le fun μ y hy => by
      obtain ⟨n, hn⟩ := (End.iSup_wordKer_eq_top_iff _).mp
        (iSup_wordKer_isotypicMap_eq_top fun l => (hβ l).iSup_wordKer_eq_top) y
      exact isotypicCoord_mem_of_mem_wordKer hβ hwt hF hE n μ y hy.left hy.right hn l j
  exact hle (hL hx)

/-- Suppose that every `V_λ` has a raising basis `β_λ` (`TauCeti.IsRaisingBasis`) with distinguished
member `u_λ`, and that the weights of the `u_λ` for different `λ` are different. Let `L` be an
`O`-submodule of `⨁ V_λ ⊗ H_λ` that is stable under the raising and lowering operators and is the
sum of its weight parts. Then, for every ideal `I` of `O`, an element lies in `I L` if and only if
its coefficients with respect to the `β_λ` lie in the `I T_λ`, where `T_λ = {h | u_λ ⊗ h ∈ L}`. -/
theorem mem_smul_iff_forall_isotypicCoord_mem [DecidableEq Λ]
    (hwt : Function.Injective fun l => wt l (u l))
    (hF : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => F l k) x ∈ L)
    (hE : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => E l k) x ∈ L)
    (hL : L ≤ ⨆ μ, L ⊓ (isotypicWeightSpace H β wt μ).restrictScalars O) {I : Ideal O}
    {x : ⨁ l, V l ⊗[K] H l} :
    x ∈ I • L ↔ ∀ l j, isotypicCoord β l j x ∈ I • multiplicityLattice β u L l := by
  refine ⟨fun hx l j => Submodule.map_mem_smul
    (fun y hy => (mem_iff_forall_isotypicCoord_mem hβ hwt hF hE hL).mp hy l j) hx, fun hx => ?_⟩
  refine mem_of_forall_lof_tmul_isotypicCoord_mem β (A := (I • L).toAddSubmonoid) fun l j => ?_
  rw [← isotypicIncl_apply]
  exact isotypicIncl_mem_smul (hβ l).mem_span hF j (hx l j)

/-- Suppose that every `V_λ` has a raising basis `β_λ` (`TauCeti.IsRaisingBasis`) with distinguished
member `u_λ`, and that the weights of the `u_λ` for different `λ` are different. Let `L` be an
`O`-submodule of `⨁ V_λ ⊗ H_λ` that is stable under the raising and lowering operators and is the
sum of its weight parts. If `L` is projective, then so is `T_λ = {h | u_λ ⊗ h ∈ L}`, which is a
direct summand of `L`. -/
theorem projective_multiplicityLattice [DecidableEq Λ] [Module.Projective O L]
    (hwt : Function.Injective fun l => wt l (u l))
    (hF : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => F l k) x ∈ L)
    (hE : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => E l k) x ∈ L)
    (hL : L ≤ ⨆ μ, L ⊓ (isotypicWeightSpace H β wt μ).restrictScalars O) (l : Λ) :
    Module.Projective O (multiplicityLattice β u L l) := by
  refine .of_split
    (((isotypicIncl β l (u l)).restrictScalars O).restrict
      fun t ht => by simpa using isotypicIncl_mem (hβ l).mem_span hF (u l) ht)
    (((isotypicCoord β l (u l)).restrictScalars O).restrict fun x hx => by
      simpa using (mem_iff_forall_isotypicCoord_mem hβ hwt hF hE hL).mp hx l (u l)) ?_
  refine LinearMap.ext fun t => Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearMap.restrict_apply, LinearMap.restrictScalars_apply,
    LinearMap.id_apply, isotypicCoord_isotypicIncl_self]

/-- Suppose that every `V_λ` has a raising basis `β_λ` (`TauCeti.IsRaisingBasis`) with distinguished
member `u_λ`, and that the weights of the `u_λ` for different `λ` are different. Let `L` be an
`O`-submodule of `⨁ V_λ ⊗ H_λ` that is stable under the raising and lowering operators and is the
sum of its weight parts. If `L` spans `⨁ V_λ ⊗ H_λ` over `K`, then `T_λ = {h | u_λ ⊗ h ∈ L}` spans
`H_λ` over `K`. -/
theorem span_multiplicityLattice_eq_top [DecidableEq Λ]
    (hwt : Function.Injective fun l => wt l (u l))
    (hF : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => F l k) x ∈ L)
    (hE : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => E l k) x ∈ L)
    (hL : L ≤ ⨆ μ, L ⊓ (isotypicWeightSpace H β wt μ).restrictScalars O)
    (hspan : Submodule.span K (L : Set (⨁ l, V l ⊗[K] H l)) = ⊤) (l : Λ) :
    Submodule.span K (multiplicityLattice β u L l : Set (H l)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  -- `u_λ ⊗ x` lies in the `K`-span of `L`, and the coefficients of the members of `L` lie in `T_λ`.
  rw [← isotypicCoord_isotypicIncl_self β l (u l) x]
  exact Submodule.mapsTo_span
    (fun y hy => (mem_iff_forall_isotypicCoord_mem hβ hwt hF hE hL).mp hy l (u l))
    (hspan ▸ Submodule.mem_top)

/-- Suppose that every `V_λ` has a raising basis `β_λ` (`TauCeti.IsRaisingBasis`) with distinguished
member `u_λ`, and that the weights of the `u_λ` for different `λ` are different. Let `L` be an
`O`-submodule of `⨁ V_λ ⊗ H_λ` that is stable under the raising and lowering operators and is the
sum of its weight parts. If families `t_λ` in `H_λ` generate the `T_λ = {h | u_λ ⊗ h ∈ L}` over `O`,
then the `c ⊗ t_λ a` for `c` in `β_λ` generate `L` over `O`. -/
theorem span_range_isotypicIncl_eq [DecidableEq Λ]
    (hwt : Function.Injective fun l => wt l (u l))
    (hF : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => F l k) x ∈ L)
    (hE : ∀ k, ∀ x ∈ L, isotypicMap H (fun l => E l k) x ∈ L)
    (hL : L ≤ ⨆ μ, L ⊓ (isotypicWeightSpace H β wt μ).restrictScalars O)
    {α : Λ → Type*} {t : ∀ l, α l → H l}
    (ht : ∀ l, Submodule.span O (Set.range (t l)) = multiplicityLattice β u L l) :
    Submodule.span O (Set.range fun p : Σ l, ι l × α l => isotypicIncl β p.1 p.2.1 (t p.1 p.2.2)) =
      L := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx => ?_
  · rintro _ ⟨⟨l, j, a⟩, rfl⟩
    exact isotypicIncl_mem (hβ l).mem_span hF j (ht l ▸ Submodule.subset_span ⟨a, rfl⟩)
  · refine mem_of_forall_lof_tmul_isotypicCoord_mem β (A := (Submodule.span O (Set.range
      fun p : Σ l, ι l × α l => isotypicIncl β p.1 p.2.1 (t p.1 p.2.2))).toAddSubmonoid)
      fun l j => ?_
    rw [← isotypicIncl_apply]
    have hxl := (mem_iff_forall_isotypicCoord_mem hβ hwt hF hE hL).mp hx l j
    rw [← ht l] at hxl
    refine Submodule.mapsTo_span (f := (isotypicIncl β l j).restrictScalars O)
      (Set.mapsTo_range_iff.mpr fun a => ?_) hxl
    exact ⟨⟨l, j, a⟩, by rw [LinearMap.restrictScalars_apply]⟩

end Raising

end Lattice

section NoZeroDivisors

variable {κ X K O V ι : Type*} [CommRing K] [NoZeroDivisors K] [CommRing O]
  [IsLocalRing O] [Algebra O K] [AddCommGroup V] [Module K V] [Module O V]
  {F E : κ → End K V} {shift : κ → X → X} {β : Basis ι K V} {wt : ι → X} {u : ι}

/-- Let `u` be the distinguished member of a raising basis of `V`, where `K` has no zero divisors.
If some nonzero element of weight `μ` of `V ⊗ K` is killed by all words of length `n` in the raising
operators, then so is `u ⊗ 1`. Here `V ⊗ K` is a direct sum with one summand. -/
private theorem IsRaisingBasis.lof_tmul_one_mem_wordKer (hβ : IsRaisingBasis O F E shift β wt u)
    (n : ℕ) : ∀ μ, ∀ x ∈ isotypicWeightSpace (fun _ : Unit => K) (fun _ => β) (fun _ => wt) μ,
      x ≠ 0 → x ∈ End.wordKer (fun k => isotypicMap (fun _ : Unit => K) fun _ => E k) n →
        isotypicIncl (fun _ : Unit => β) () u (1 : K) ∈
          End.wordKer (fun k => isotypicMap (fun _ : Unit => K) fun _ => E k) n := by
  induction n with
  | zero => exact fun μ x _ hx0 hx => absurd (by simpa using hx) hx0
  | succ n ih =>
    intro μ x hxμ hx0 hx
    by_cases hE : ∀ k, isotypicMap (fun _ : Unit => K) (fun _ => E k) x = 0
    swap
    · obtain ⟨k, hk⟩ := not_forall.mp hE
      exact End.monotone_wordKer _ n.le_succ <| ih _ _
        (isotypicMap_mem_isotypicWeightSpace (fun _ => hβ.wt_eq_shift k) hxμ) hk
        ((End.mem_wordKer_succ _).mp hx k)
    -- `x` is killed by all raising operators, which detect the members of `β` other than `u`.
    have hμ : wt u = μ := by
      by_contra hμ
      refine hx0 (isotypicCoord_ext (fun _ => β) fun l j => ?_)
      rw [map_zero, ← Submodule.mem_bot O]
      exact IsRaisingBasis.isotypicCoord_mem_of_wt_ne (F := fun _ : Unit => F) (E := fun _ => E)
        (β := fun _ => β) (wt := fun _ => wt) (u := fun _ => u) (l := l) hβ hμ hxμ
        (fun k j => by rw [hE k, map_zero]; exact zero_mem _) j
    subst hμ
    -- So `x` is `u ⊗ a` with `a ≠ 0`, and the raising operators also kill `u ⊗ 1`.
    obtain ⟨a, rfl⟩ : ∃ a, x = isotypicIncl (fun _ : Unit => β) () u a :=
      ⟨isotypicCoord (fun _ => β) () u x, sub_eq_zero.mp <|
        isotypicCoord_ext (fun _ => β) fun l j => by
          rw [map_zero]
          exact (Submodule.mem_bot K).mp <| isotypicCoord_sub_isotypicIncl_mem (l := ())
            (wt := fun _ : Unit => wt) (T := fun _ => ⊥) hβ.eq_of_wt_eq hxμ
            (fun l' hl => absurd (Subsingleton.elim () l') hl) l j⟩
    have ha : a ≠ 0 := fun ha => hx0 (by rw [ha, map_zero])
    refine (End.mem_wordKer_succ _).mpr fun k => ?_
    have := Module.Free.of_basis β
    have hk : isotypicMap (fun _ : Unit => K) (fun _ => E k)
        (isotypicIncl (fun _ : Unit => β) () u (1 : K)) = 0 :=
      (smul_eq_zero_iff_right ha).mp <| by
        rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, hE k]
    rw [hk]
    exact zero_mem _

/-- If `K` has no zero divisors, then the raising operators kill the distinguished member of a
raising basis. -/
theorem IsRaisingBasis.raising_apply_eq_zero (hβ : IsRaisingBasis O F E shift β wt u) (k : κ) :
    E k (β u) = 0 := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · have := Module.subsingleton K V
    exact Subsingleton.elim _ _
  by_contra hk
  have hinj {v : V} (hv : lof K Unit (fun _ => V ⊗[K] K) () (v ⊗ₜ 1) = 0) : v = 0 := by
    simpa using congrArg
      ((TensorProduct.rid K V).toLinearMap ∘ₗ DirectSum.component K Unit (fun _ => V ⊗[K] K) ()) hv
  -- Take the least `n` such that all words of length `n` kill `u ⊗ 1`. Then `Eₖ u ⊗ 1` is killed by
  -- all words of length `n - 1`, and hence so is `u ⊗ 1`.
  have hex := (End.iSup_wordKer_eq_top_iff _).mp
    (iSup_wordKer_isotypicMap_eq_top (H := fun _ : Unit => K) fun _ => hβ.iSup_wordKer_eq_top)
    (isotypicIncl (fun _ : Unit => β) () u (1 : K))
  classical
  obtain ⟨n, hn, hmin⟩ := Nat.findX hex
  cases n with
  | zero => exact β.ne_zero u (hinj (by simpa [isotypicIncl_apply] using hn))
  | succ n =>
    have hu : isotypicIncl (fun _ : Unit => β) () u (1 : K) ∈
        isotypicWeightSpace (fun _ : Unit => K) (fun _ => β) (fun _ => wt) (wt u) :=
      isotypicIncl_mem_isotypicWeightSpace (fun _ => β) (fun _ => wt) () u 1
    refine hmin n n.lt_succ_self (hβ.lof_tmul_one_mem_wordKer n _ _
      (isotypicMap_mem_isotypicWeightSpace (fun _ => hβ.wt_eq_shift k) hu) (fun h0 => hk ?_)
      ((End.mem_wordKer_succ _).mp hn k))
    exact hinj (by rwa [isotypicMap_isotypicIncl] at h0)

end NoZeroDivisors

end TauCeti
