/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
public import TauCeti.RepresentationTheory.Quiver.Zigzag.AInfinity.Backtrack
public import TauCeti.RepresentationTheory.Quiver.Zigzag.AInfinity.NonFormal

/-!
# A quartic `A∞` structure on the affine `D₄` zigzag algebra, after Liu--Wang

Liu and Wang (Example 4.7) describe a nontrivial minimal `A∞` deformation of the zigzag algebra of
the affine `D₄` graph whose only higher operation on arrows is a quartic operation `m₄` built from
one closed walk. They give its values only up to scalar. This file studies the operation with the
same support and one common scalar on its four values. The common scalar is a choice made here, and
the resulting algebra is formal, so it is not the nontrivial deformation that they describe. In
the numbering of `TauCeti.AffineDynkinType.graph (D 4)`, node `1` is the centre, of valency four,
and `0, 2, 3, 4` are leaves. Write `α_l` for the arrow from a leaf `l` to the centre and `β_l` for
the arrow from the centre to `l`. Liu--Wang's two leaves `1` and `4` are taken to be the nodes `0`
and `4`. For one common scalar `c`, the operation `m₄` vanishes on every arrow quadruple other than
the four cyclic rotations of the closed walk `β₄ α₁ β₁ α₄`, and on those it takes the values

```text
m₄(β₄, α₁, β₁, α₄) = c β₄ α₄,      m₄(α₄, β₄, α₁, β₁) = c α₁ β₁,
m₄(β₁, α₄, β₄, α₁) = c β₁ α₁,      m₄(α₁, β₁, α₄, β₄) = c α₄ β₄.
```

Products are in Tau Ceti's later-factor-first order, so the last input of each word is traversed
first, and each value is the volume class at the base of the walk. Each rotation of the walk gives
a loop operation `TauCeti.zigzagLoopOperation`, and `m₄` is `c` times their sum. The general
construction `TauCeti.zigzagLoopAInfinityAlgebra` therefore proves the Stasheff identities, with
arrows in cohomological degree `1`. It also shows that the resulting algebra is minimal and
strictly unital, and that `m₄` has bidegree `(-2, 2)` for the cohomological and Adams gradings.

With equal values on the four rotations, as displayed, this operation is a Hochschild coboundary
of the strict zigzag algebra in Tau Ceti's sign conventions. The four rotations of the walk are the
backtrack walks of the pairs `(β₁, α₄)` and `(β₄, α₁)` and their rotations by one step, so `m₄` is
the coboundary of `c` times the backtrack cochain of these pairs, which sends `(β₁, α₄, β₄)` to
`β₁` and `(β₄, α₁, β₁)` to `β₄` (`TauCeti.zigzagBacktrackOperation_coboundary`). Hence the
algebra is `A∞` isomorphic to the strict zigzag algebra, through an isomorphism whose linear part
is the identity, and it is formal (`TauCeti.isFormal_liuWangAffineD4AInfinityAlgebra`). In these
conventions the displayed values therefore define the trivial `A∞` deformation.

A single rotation is not a coboundary. The loop operation of the walk `β₄ α₁ β₁ α₄` alone, with
coefficient one, is a Hochschild cocycle
(`TauCeti.hochschildDifferential_obstruction_zigzagLoopAInfinityAlgebra`) which is not a
coboundary, since the centre has four distinct neighbours
(`TauCeti.not_exists_hochschildDifferential_eq_obstruction_liuWangAffineD4Walk`); see
`TauCeti.RepresentationTheory.Quiver.Zigzag.AInfinity.HochschildClass`. In particular `HH^{4, -2}`
of the affine `D₄` zigzag algebra is nonzero (see `TauCeti.not_hochschildVanishesAt_four_affineD`
in `TauCeti.RepresentationTheory.Quiver.Zigzag.AInfinity.Affine.D.Basic`). Over every nontrivial
commutative ring, the loop deformation of the single walk is moreover not formal, that is not `A∞`
isomorphic to the strict zigzag algebra
(`TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_liuWangAffineD4Walk`), so the affine `D₄`
zigzag algebra is not intrinsically formal (see `TauCeti.not_isIntrinsicallyFormal_affineD` in
`TauCeti.RepresentationTheory.Quiver.Zigzag.AInfinity.Affine.D.Basic`).

## Main definitions

* `TauCeti.liuWangAffineD4Walk`: the closed walk `β₄ α₁ β₁ α₄`, as four darts in product order.
* `TauCeti.liuWangAffineD4AInfinityAlgebra`: the `A∞` algebra with common scalar `c`.
* `TauCeti.zigzagAlgebraLiuWangAffineD4`: the same algebra transported to the public affine `D₄`
  zigzag algebra.
* `TauCeti.liuWangAffineD4BacktrackPairs`: the pairs `(β₁, α₄)` and `(β₄, α₁)`, whose backtrack
  cochain bounds `m₄`.

## Main results

* `TauCeti.liuWangAffineD4AInfinityAlgebra_m_four_values`: the four displayed values of `m₄`.
* `TauCeti.liuWangAffineD4AInfinityAlgebra_m_four_eq_zero`: `m₄` vanishes on every other arrow
  quadruple.
* `TauCeti.liuWangAffineD4AInfinityAlgebra_m_eq_zero`: there are no other higher operations.
* `TauCeti.isMinimal_liuWangAffineD4AInfinityAlgebra`,
  `TauCeti.strictUnit_one_liuWangAffineD4AInfinityAlgebra` and
  `TauCeti.isHomogeneous_liuWangAffineD4AInfinityAlgebra_m_adams`: the algebra is minimal and
  strictly unital, and `m₄` has bidegree `(-2, 2)`.
* `TauCeti.exists_isIso_liuWangAffineD4AInfinityAlgebra` and
  `TauCeti.isFormal_liuWangAffineD4AInfinityAlgebra`: the algebra is `A∞` isomorphic to the strict
  zigzag algebra, and formal.
* `TauCeti.isZigzagAInfinityDeformation_zigzagAlgebraLiuWangAffineD4` and
  `TauCeti.isFormal_zigzagAlgebraLiuWangAffineD4`: the transported algebra is a formal minimal
  strictly unital `A∞` deformation of the public affine `D₄` zigzag algebra.
* `TauCeti.not_exists_hochschildDifferential_eq_obstruction_liuWangAffineD4Walk`: the loop operation
  of the walk alone is not a Hochschild coboundary.
* `TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_liuWangAffineD4Walk`: over every nontrivial
  commutative ring, the loop deformation of the walk alone is not formal.

## References

* Junyang Liu and Zhengfang Wang, *A-infinity deformations of zigzag algebras via Ginzburg dg
  algebras*,
  Example 4.7.
-/

public section

namespace TauCeti

open PathAlgebra DoubledQuiver

universe w

/-- **Liu--Wang's closed walk** `β₄ α₁ β₁ α₄` in the affine `D₄` graph, listed in product order:
the darts `1 → 4`, `0 → 1`, `1 → 0` and `4 → 1`. Read from the last entry, it is the walk
`4 → 1 → 0 → 1 → 4`. -/
def liuWangAffineD4Walk : Fin 4 → (AffineDynkinType.D 4).graph.Dart :=
  ![⟨(1, 4), (AffineDynkinType.graph_D_adj le_rfl).2 (by decide)⟩,
    ⟨(0, 1), (AffineDynkinType.graph_D_adj le_rfl).2 (by decide)⟩,
    ⟨(1, 0), (AffineDynkinType.graph_D_adj le_rfl).2 (by decide)⟩,
    ⟨(4, 1), (AffineDynkinType.graph_D_adj le_rfl).2 (by decide)⟩]

/-- The darts of Liu--Wang's walk are pairwise distinct. -/
theorem liuWangAffineD4Walk_injective : Function.Injective liuWangAffineD4Walk := by
  decide

/-- Consecutive darts of every cyclic rotation of Liu--Wang's walk are composable, cyclically. -/
theorem liuWangAffineD4Walk_sub_fst_eq_snd (i j : Fin 4) :
    (liuWangAffineD4Walk (i - j)).fst = (liuWangAffineD4Walk (i + 1 - j)).snd := by
  revert i j
  decide

variable (k : Type w) [CommRing k]

/-- The class in the affine `D₄` zigzag algebra of the arrow of the `i`-th dart of Liu--Wang's walk:
`β₄`, `α₁`, `β₁` and `α₄` for `i = 0, 1, 2, 3`. -/
noncomputable def liuWangAffineD4Arrow (i : Fin 4) :
    nonisolatedZigzagQuotient k (AffineDynkinType.D 4).graph :=
  zigzagMk k _ (ofArrow (arrow _ (liuWangAffineD4Walk i).adj))

/-- The coefficients of the common-scalar quartic operation: the scalar `c` on each of the four
cyclic rotations of the walk, and zero elsewhere. -/
noncomputable def liuWangAffineD4Coefficients (c : k) :
    (Fin 4 → (AffineDynkinType.D 4).graph.Dart) →₀ k :=
  ∑ j : Fin 4, Finsupp.single (fun i ↦ liuWangAffineD4Walk (i - j)) c

variable {k} in
open scoped Classical in
/-- The coefficient of four darts is `c` exactly when they form a cyclic rotation of Liu--Wang's
walk. -/
theorem liuWangAffineD4Coefficients_apply (c : k) (d : Fin 4 → (AffineDynkinType.D 4).graph.Dart) :
    liuWangAffineD4Coefficients k c d =
      if ∃ j, d = fun i ↦ liuWangAffineD4Walk (i - j) then c else 0 := by
  have hinj (j j' : Fin 4) :
      ((fun i ↦ liuWangAffineD4Walk (i - j)) = fun i ↦ liuWangAffineD4Walk (i - j')) ↔ j = j' := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have h0 := liuWangAffineD4Walk_injective (congrFun h 0)
    simpa using h0
  simp only [liuWangAffineD4Coefficients, sum_apply, Finsupp.single_apply]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    simp only [hinj]
    simp
  · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hj ↦ h ⟨j, hj⟩

variable {k} in
/-- The common-scalar coefficients are supported on closed walks, read in product order. -/
theorem fst_eq_snd_of_mem_support_liuWangAffineD4Coefficients (c : k) :
    ∀ w ∈ (liuWangAffineD4Coefficients k c).support, ∀ i, (w i).fst = (w (i + 1)).snd := by
  classical
  intro w hw i
  rw [Finsupp.mem_support_iff, liuWangAffineD4Coefficients_apply] at hw
  split_ifs at hw with h
  · obtain ⟨j, rfl⟩ := h
    exact liuWangAffineD4Walk_sub_fst_eq_snd i j
  · exact absurd rfl hw

/-- **The common-scalar `A∞` algebra on the affine `D₄` zigzag algebra**, with scalar `c`: the
path-length graded zigzag algebra with `m₂` the product and `m₄` equal to `c` times the sum of the
loop operations of the four cyclic rotations of the walk `β₄ α₁ β₁ α₄`.

Liu and Wang (Example 4.7) describe a nontrivial deformation with the same support and give its
values only up to scalar. The common scalar is a choice made here. The algebra is formal
(`TauCeti.isFormal_liuWangAffineD4AInfinityAlgebra`), so it is not the nontrivial deformation that
they describe. -/
noncomputable def liuWangAffineD4AInfinityAlgebra (c : k) :
    AInfinityAlgebra k (nonisolatedZigzagQuotient k (AffineDynkinType.D 4).graph) :=
  zigzagLoopAInfinityAlgebra (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide))
    (liuWangAffineD4Coefficients k c) (fst_eq_snd_of_mem_support_liuWangAffineD4Coefficients c)

variable {k}

/-- The binary operation of the common-scalar algebra is the product of the zigzag algebra. -/
@[simp]
theorem liuWangAffineD4AInfinityAlgebra_m_two_apply (c : k)
    (x : Fin 2 → nonisolatedZigzagQuotient k (AffineDynkinType.D 4).graph) :
    (liuWangAffineD4AInfinityAlgebra k c).m 2 x = x 0 * x 1 :=
  zigzagLoopAInfinityAlgebra_m_two_apply _ _ x

/-- **The common-scalar algebra has no higher operations other than `m₄`.** -/
theorem liuWangAffineD4AInfinityAlgebra_m_eq_zero (c : k) {n : ℕ} (h₂ : n ≠ 2) (h₄ : n ≠ 4) :
    (liuWangAffineD4AInfinityAlgebra k c).m n = 0 :=
  zigzagLoopAInfinityAlgebra_m_eq_zero _ _ h₂ h₄

/-- On a cyclic rotation of Liu--Wang's walk, `m₄` is `c` times the volume class at the base of the
rotated walk. -/
theorem liuWangAffineD4AInfinityAlgebra_m_four_rotate (c : k) (j : Fin 4) :
    (liuWangAffineD4AInfinityAlgebra k c).m 4 (fun i ↦ liuWangAffineD4Arrow k (i - j)) =
      c • zigzagVolume k _ (liuWangAffineD4Walk (-j)).snd := by
  classical
  have h := zigzagLoopAInfinityAlgebra_m_ofArrow
    (hns := AffineDynkinType.exists_adj_graph (t := .D 4) (by decide))
    (liuWangAffineD4Coefficients k c)
    (fst_eq_snd_of_mem_support_liuWangAffineD4Coefficients c) (by norm_num)
    fun i ↦ liuWangAffineD4Walk (i - j)
  rw [liuWangAffineD4Coefficients_apply, ite_eq_left ⟨j, rfl⟩, zero_sub] at h
  exact h

/-- **The four values of `m₄`**, in the order of Liu--Wang's Example 4.7:
`m₄(β₄, α₁, β₁, α₄) = c β₄ α₄`, `m₄(α₄, β₄, α₁, β₁) = c α₁ β₁`, `m₄(β₁, α₄, β₄, α₁) = c β₁ α₁` and
`m₄(α₁, β₁, α₄, β₄) = c α₄ β₄`, where `β₄, α₁, β₁, α₄` are the arrows
`TauCeti.liuWangAffineD4Arrow 0, 1, 2, 3`. -/
theorem liuWangAffineD4AInfinityAlgebra_m_four_values (c : k) :
    (liuWangAffineD4AInfinityAlgebra k c).m 4
        ![liuWangAffineD4Arrow k 0, liuWangAffineD4Arrow k 1, liuWangAffineD4Arrow k 2,
          liuWangAffineD4Arrow k 3] = c • (liuWangAffineD4Arrow k 0 * liuWangAffineD4Arrow k 3) ∧
      (liuWangAffineD4AInfinityAlgebra k c).m 4
        ![liuWangAffineD4Arrow k 3, liuWangAffineD4Arrow k 0, liuWangAffineD4Arrow k 1,
          liuWangAffineD4Arrow k 2] = c • (liuWangAffineD4Arrow k 1 * liuWangAffineD4Arrow k 2) ∧
      (liuWangAffineD4AInfinityAlgebra k c).m 4
        ![liuWangAffineD4Arrow k 2, liuWangAffineD4Arrow k 3, liuWangAffineD4Arrow k 0,
          liuWangAffineD4Arrow k 1] = c • (liuWangAffineD4Arrow k 2 * liuWangAffineD4Arrow k 1) ∧
      (liuWangAffineD4AInfinityAlgebra k c).m 4
        ![liuWangAffineD4Arrow k 1, liuWangAffineD4Arrow k 2, liuWangAffineD4Arrow k 3,
          liuWangAffineD4Arrow k 0] =
        c • (liuWangAffineD4Arrow k 3 * liuWangAffineD4Arrow k 0) := by
  -- each value is the volume class at the base of the rotated walk, which is the product of a
  -- dart of the walk with its reverse
  have hmul (d e : (AffineDynkinType.D 4).graph.Dart) (h : e = d.symm) :
      zigzagMk k _ (ofArrow (arrow _ d.adj)) * zigzagMk k _ (ofArrow (arrow _ e.adj)) =
        zigzagVolume k _ d.snd := by
    subst h
    exact zigzagMk_ofArrow_mul_ofArrow_symm k _ d
  have hsymm (i i' : Fin 4) (h : liuWangAffineD4Walk i' = (liuWangAffineD4Walk i).symm) :
      liuWangAffineD4Arrow k i * liuWangAffineD4Arrow k i' =
        zigzagVolume k _ (liuWangAffineD4Walk i).snd :=
    hmul _ _ h
  have hrot (j : Fin 4) (y : Fin 4 → nonisolatedZigzagQuotient k (AffineDynkinType.D 4).graph)
      (hy : y = fun i ↦ liuWangAffineD4Arrow k (i - j)) :
      (liuWangAffineD4AInfinityAlgebra k c).m 4 y =
        c • zigzagVolume k _ (liuWangAffineD4Walk (-j)).snd := by
    rw [hy]
    exact liuWangAffineD4AInfinityAlgebra_m_four_rotate c j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrot 0 _ (by ext i; fin_cases i <;> rfl), hsymm 0 3 (by decide)]
    rfl
  · rw [hrot 1 _ (by ext i; fin_cases i <;> rfl), hsymm 1 2 (by decide)]
    rfl
  · rw [hrot 2 _ (by ext i; fin_cases i <;> rfl), hsymm 2 1 (by decide)]
    rfl
  · rw [hrot 3 _ (by ext i; fin_cases i <;> rfl), hsymm 3 0 (by decide)]
    rfl

/-- **`m₄` vanishes on every other arrow quadruple**: on the arrows of four darts that do not form
a cyclic rotation of Liu--Wang's walk, the quartic operation is zero. -/
theorem liuWangAffineD4AInfinityAlgebra_m_four_eq_zero (c : k)
    (d : Fin 4 → (AffineDynkinType.D 4).graph.Dart)
    (hd : ∀ j, d ≠ fun i ↦ liuWangAffineD4Walk (i - j)) :
    (liuWangAffineD4AInfinityAlgebra k c).m 4
        (fun i ↦ zigzagMk k _ (ofArrow (arrow _ (d i).adj))) = 0 := by
  classical
  rw [liuWangAffineD4AInfinityAlgebra,
    zigzagLoopAInfinityAlgebra_m_ofArrow (n := 4) _ _ (by norm_num),
    liuWangAffineD4Coefficients_apply, ite_eq_right fun ⟨j, hj⟩ ↦ hd j hj, zero_smul]

/-- The common-scalar algebra is minimal. -/
theorem isMinimal_liuWangAffineD4AInfinityAlgebra (c : k) :
    (liuWangAffineD4AInfinityAlgebra k c).IsMinimal :=
  isMinimal_zigzagLoopAInfinityAlgebra _ _

/-- The common-scalar algebra is strictly unital, with the unit of the zigzag algebra as strict
unit. -/
theorem strictUnit_one_liuWangAffineD4AInfinityAlgebra (c : k) :
    (liuWangAffineD4AInfinityAlgebra k c).StrictUnit 1 :=
  strictUnit_one_zigzagLoopAInfinityAlgebra _ _

/-- **The bidegree of the operations**: for the Adams grading, the negative of path length,
`m n` is homogeneous of degree `n - 2`. With its cohomological degree `2 - n`, `m₄` has bidegree
`(-2, 2)` when each arrow has bidegree `(1, -1)`. -/
theorem isHomogeneous_liuWangAffineD4AInfinityAlgebra_m_adams (c : k) (n : ℕ) :
    MultilinearMap.IsHomogeneous ((liuWangAffineD4AInfinityAlgebra k c).m n)
      (fun _ q ↦ zigzagIntegerGrade k (AffineDynkinType.D 4).graph (-q))
      (fun q ↦ zigzagIntegerGrade k (AffineDynkinType.D 4).graph (-q)) ((n : ℤ) - 2) :=
  isHomogeneous_zigzagLoopAInfinityAlgebra_m_adams _ _ n

/-! ### Formality -/

/-- The two pairs of darts whose backtrack operations bound the common-scalar quartic
operation:
`(β₁, α₄)` and `(β₄, α₁)`. -/
def liuWangAffineD4BacktrackPairs :
    Finset ((AffineDynkinType.D 4).graph.Dart × (AffineDynkinType.D 4).graph.Dart) :=
  {(liuWangAffineD4Walk 2, liuWangAffineD4Walk 3), (liuWangAffineD4Walk 0, liuWangAffineD4Walk 1)}

/-- In each of these backtrack pairs, the first dart starts where the second ends. -/
theorem fst_eq_snd_of_mem_liuWangAffineD4BacktrackPairs :
    ∀ p ∈ liuWangAffineD4BacktrackPairs, p.1.fst = p.2.snd := by
  simp only [liuWangAffineD4BacktrackPairs, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  decide

/-- No first dart of one of these backtrack pairs is reverse to the first dart of another. -/
theorem ne_symm_of_mem_liuWangAffineD4BacktrackPairs :
    ∀ p ∈ liuWangAffineD4BacktrackPairs, ∀ q ∈ liuWangAffineD4BacktrackPairs, q.1 ≠ p.1.symm := by
  simp only [liuWangAffineD4BacktrackPairs, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  decide

/-- **The common-scalar coefficients are backtrack coefficients**: the four cyclic rotations of the
walk `β₄ α₁ β₁ α₄` are the backtrack walks of `(β₁, α₄)` and `(β₄, α₁)` and their rotations by one
step. -/
theorem liuWangAffineD4Coefficients_eq_zigzagBacktrackCoefficients (c : k) :
    liuWangAffineD4Coefficients k c =
      zigzagBacktrackCoefficients liuWangAffineD4BacktrackPairs fun _ ↦ c := by
  have hrot (j : Fin 4) (w : Fin 4 → (AffineDynkinType.D 4).graph.Dart)
      (hw : ∀ i, w i = liuWangAffineD4Walk (i - j)) :
      Finsupp.single w c = Finsupp.single (fun i ↦ liuWangAffineD4Walk (i - j)) c :=
    congrArg (Finsupp.single · c) (funext hw)
  rw [liuWangAffineD4Coefficients, zigzagBacktrackCoefficients_def, liuWangAffineD4BacktrackPairs,
    Finset.sum_pair (by decide), Fin.sum_univ_four,
    hrot 3 (zigzagBacktrackWalk _ (liuWangAffineD4Walk 2) (liuWangAffineD4Walk 3))
      (by rw [zigzagBacktrackWalk_def]; decide),
    hrot 2 (fun i ↦ zigzagBacktrackWalk _ (liuWangAffineD4Walk 2) (liuWangAffineD4Walk 3) (i + 1))
      (by rw [zigzagBacktrackWalk_def]; decide),
    hrot 1 (zigzagBacktrackWalk _ (liuWangAffineD4Walk 0) (liuWangAffineD4Walk 1))
      (by rw [zigzagBacktrackWalk_def]; decide),
    hrot 0 (fun i ↦ zigzagBacktrackWalk _ (liuWangAffineD4Walk 0) (liuWangAffineD4Walk 1) (i + 1))
      (by rw [zigzagBacktrackWalk_def]; decide)]
  abel

/-- **The common-scalar `A∞` algebra is `A∞` isomorphic to the strict zigzag algebra**, through an
isomorphism with linear part the identity: the quartic operation is the Hochschild coboundary of
the backtrack cochain of `(β₁, α₄)` and `(β₄, α₁)`, scaled by `c`
(`TauCeti.zigzagBacktrackAInfinityHom`). -/
theorem exists_isIso_liuWangAffineD4AInfinityAlgebra (c : k) :
    ∃ f : AInfinityHom (liuWangAffineD4AInfinityAlgebra k c)
        (zigzagStrictAInfinityAlgebra k
          (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide))),
      f.IsIso ∧ f.linearPart = LinearMap.id := by
  have hcongr : ∀ (c₁ c₂ : (Fin 4 → (AffineDynkinType.D 4).graph.Dart) →₀ k) (_ : c₁ = c₂) hc₁ hc₂,
      zigzagLoopAInfinityAlgebra (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide)) c₁
        hc₁ =
      zigzagLoopAInfinityAlgebra (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide)) c₂
        hc₂ := by
    rintro _ _ rfl _ _
    rfl
  rw [liuWangAffineD4AInfinityAlgebra,
    hcongr _ _ (liuWangAffineD4Coefficients_eq_zigzagBacktrackCoefficients c) _
      (fst_eq_snd_of_mem_support_zigzagBacktrackCoefficients _
        fst_eq_snd_of_mem_liuWangAffineD4BacktrackPairs)]
  exact ⟨_, isIso_zigzagBacktrackAInfinityHom _ _ fst_eq_snd_of_mem_liuWangAffineD4BacktrackPairs
    ne_symm_of_mem_liuWangAffineD4BacktrackPairs,
    linearPart_zigzagBacktrackAInfinityHom _ _ _ _⟩

/-- **The common-scalar `A∞` algebra is formal**, for every scalar `c`: the displayed quartic
operation `m₄` is a Hochschild coboundary of the strict zigzag algebra, so it defines the trivial
`A∞` deformation. -/
theorem isFormal_liuWangAffineD4AInfinityAlgebra (c : k) :
    (liuWangAffineD4AInfinityAlgebra k c).IsFormal := by
  simp only [liuWangAffineD4AInfinityAlgebra,
    liuWangAffineD4Coefficients_eq_zigzagBacktrackCoefficients]
  exact isFormal_zigzagLoopAInfinityAlgebra_zigzagBacktrackCoefficients _ _
    fst_eq_snd_of_mem_liuWangAffineD4BacktrackPairs ne_symm_of_mem_liuWangAffineD4BacktrackPairs

/-! ### Transport to the public affine `D₄` zigzag algebra -/

private instance : (AffineDynkinType.D 4).nodes.AtLeastTwo := ⟨by decide⟩

variable (k) in
/-- **The common-scalar quartic `A∞` algebra on the public affine `D₄` zigzag algebra**,
with scalar `c`: the transport of `TauCeti.liuWangAffineD4AInfinityAlgebra` along
`zigzagAlgebraEquivNonisolated`.

Liu and Wang (Example 4.7) describe a nontrivial deformation with the same support and give its
values only up to scalar. The common scalar is a choice made here. The algebra is formal
(`TauCeti.isFormal_zigzagAlgebraLiuWangAffineD4`), so it is not the nontrivial deformation that they
describe. -/
noncomputable def zigzagAlgebraLiuWangAffineD4 (c : k) :
    AInfinityAlgebra k (zigzagAlgebra k (AffineDynkinType.D 4).graph) :=
  zigzagAlgebraLoopAInfinityAlgebra
    (AffineDynkinType.graph_connected (AffineDynkinType.valid_D.2 le_rfl))
    (liuWangAffineD4Coefficients k c) (fst_eq_snd_of_mem_support_liuWangAffineD4Coefficients c)

/-- The internal grading of `zigzagAlgebraLiuWangAffineD4` is `zigzagAlgebraInternalGrading`. -/
@[simp]
theorem zigzagAlgebraLiuWangAffineD4_grading (c : k) :
    (zigzagAlgebraLiuWangAffineD4 k c).grading =
      zigzagAlgebraInternalGrading k (AffineDynkinType.D 4).graph :=
  zigzagAlgebraLoopAInfinityAlgebra_grading _ _ _

/-- The binary operation of `zigzagAlgebraLiuWangAffineD4` is multiplication in
`zigzagAlgebra k (AffineDynkinType.D 4).graph`. -/
@[simp]
theorem zigzagAlgebraLiuWangAffineD4_m_two_apply (c : k)
    (x : Fin 2 → zigzagAlgebra k (AffineDynkinType.D 4).graph) :
    (zigzagAlgebraLiuWangAffineD4 k c).m 2 x = x 0 * x 1 :=
  (isZigzagAInfinityDeformation_zigzagAlgebraLoopAInfinityAlgebra _ _ _).m_two x

/-- Every operation of `zigzagAlgebraLiuWangAffineD4` other than `m₂` and `m₄` vanishes. -/
theorem zigzagAlgebraLiuWangAffineD4_m_eq_zero (c : k) {m : ℕ} (h₂ : m ≠ 2) (h₄ : m ≠ 4) :
    (zigzagAlgebraLiuWangAffineD4 k c).m m = 0 :=
  zigzagAlgebraLoopAInfinityAlgebra_m_eq_zero _ _ _ h₂ h₄

/-- The common-scalar affine `D₄` algebra is a minimal strictly unital `A∞` deformation of the
public affine `D₄` zigzag algebra. -/
theorem isZigzagAInfinityDeformation_zigzagAlgebraLiuWangAffineD4 (c : k) :
    IsZigzagAInfinityDeformation k (AffineDynkinType.D 4).graph
      (zigzagAlgebraLiuWangAffineD4 k c) :=
  isZigzagAInfinityDeformation_zigzagAlgebraLoopAInfinityAlgebra _ _ _

/-- The common-scalar four-rotation quartic algebra on the public affine `D₄` zigzag algebra is
formal for every scalar `c` (its `m₄` is a backtrack coboundary). -/
theorem isFormal_zigzagAlgebraLiuWangAffineD4 (c : k) :
    (zigzagAlgebraLiuWangAffineD4 k c).IsFormal := by
  rw [zigzagAlgebraLiuWangAffineD4, isFormal_zigzagAlgebraLoopAInfinityAlgebra_iff]
  simp only [liuWangAffineD4Coefficients_eq_zigzagBacktrackCoefficients]
  exact isFormal_zigzagLoopAInfinityAlgebra_zigzagBacktrackCoefficients _ _
    fst_eq_snd_of_mem_liuWangAffineD4BacktrackPairs ne_symm_of_mem_liuWangAffineD4BacktrackPairs

/-! ### A single rotation of the walk -/

/-- The darts into the centre `1` of the affine `D₄` graph from the leaves `0`, `2`, `3` and
`4`. -/
private def affineD4LeafDart : Fin 4 → (AffineDynkinType.D 4).graph.Dart :=
  ![⟨(0, 1), (AffineDynkinType.graph_D_adj le_rfl).2 (by decide)⟩,
    ⟨(2, 1), (AffineDynkinType.graph_D_adj le_rfl).2 (by decide)⟩,
    ⟨(3, 1), (AffineDynkinType.graph_D_adj le_rfl).2 (by decide)⟩,
    ⟨(4, 1), (AffineDynkinType.graph_D_adj le_rfl).2 (by decide)⟩]

/-- A single coefficient on Liu--Wang's walk is supported on closed walks, read in product
order. -/
theorem fst_eq_snd_of_mem_support_single_liuWangAffineD4Walk (r : k) :
    ∀ w ∈ (Finsupp.single liuWangAffineD4Walk r).support, ∀ i, (w i).fst = (w (i + 1)).snd :=
  fst_eq_snd_of_mem_support_single (fun i ↦ by simpa using liuWangAffineD4Walk_sub_fst_eq_snd i 0) r

/-- Liu--Wang's walk is the rotated backtrack walk of the darts from the leaves `4` and `0`. -/
private theorem liuWangAffineD4Walk_eq_rotate_zigzagBacktrackWalk :
    liuWangAffineD4Walk = fun t ↦
      zigzagBacktrackWalk _ (affineD4LeafDart 3).symm (affineD4LeafDart 0) (t + 1) := by
  rw [zigzagBacktrackWalk_def]
  decide

/-- The single-walk loop algebra of `liuWangAffineD4Walk` agrees with the rotated backtrack single
loop algebra of the darts from the leaves `4` and `0`. -/
private theorem zigzagLoopAInfinityAlgebra_single_liuWangAffineD4Walk_eq :
    zigzagLoopAInfinityAlgebra (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide)) _
      (fst_eq_snd_of_mem_support_single_liuWangAffineD4Walk (1 : k)) =
    zigzagLoopAInfinityAlgebra (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide)) _
      (fst_eq_snd_of_mem_support_single_rotate_zigzagBacktrackWalk
        (d := affineD4LeafDart 0) (e := affineD4LeafDart 3) (by decide) (1 : k)) := by
  -- Generalize and revert the walk-composability proof so `rw` can substitute the walk inside its
  -- dependent type.
  generalize fst_eq_snd_of_mem_support_single_liuWangAffineD4Walk (1 : k) = hc
  revert hc
  rw [liuWangAffineD4Walk_eq_rotate_zigzagBacktrackWalk]
  intro hc
  exact congrArg _ (Subsingleton.elim _ _)

/-- **The loop operation of Liu--Wang's walk alone is not a Hochschild coboundary.** With
coefficient one on the single walk `β₄ α₁ β₁ α₄`, and zero on its other rotations, the quartic
operation of the loop deformation is a Hochschild cocycle of the strict zigzag algebra
(`TauCeti.hochschildDifferential_obstruction_zigzagLoopAInfinityAlgebra`), and it is not the
Hochschild differential of any suspended cochain of degree zero. By contrast the sum of the four
rotations with equal coefficients is a coboundary
(`TauCeti.isFormal_liuWangAffineD4AInfinityAlgebra`). -/
theorem not_exists_hochschildDifferential_eq_obstruction_liuWangAffineD4Walk [Nontrivial k] :
    ¬∃ φ : ReducedTensorWords k (nonisolatedZigzagQuotient k (AffineDynkinType.D 4).graph) →ₗ[k]
        nonisolatedZigzagQuotient k (AffineDynkinType.D 4).graph,
      LinearMap.IsHomogeneous φ (ReducedTensorWords.gradedPiece
          ((zigzagStrictAInfinityAlgebra k
            (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide))).grading.shift 1))
          ((zigzagStrictAInfinityAlgebra k
            (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide))).grading.shift 1).piece 0 ∧
        (zigzagStrictAInfinityAlgebra k
            (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide))).hochschildDifferential 0
            φ =
          (zigzagLoopAInfinityAlgebra (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide))
            _ (fst_eq_snd_of_mem_support_single_liuWangAffineD4Walk (1 : k))).obstruction
            (zigzagStrictAInfinityAlgebra k
              (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide))) ⟨4, by norm_num⟩ := by
  rw [zigzagLoopAInfinityAlgebra_single_liuWangAffineD4Walk_eq]
  exact not_exists_hochschildDifferential_eq_obstruction_zigzagLoopAInfinityAlgebra_single
    (by decide) (v := 1) (by decide)

/-- **The loop operation of Liu--Wang's walk alone gives a non-formal deformation**, over every
nontrivial commutative ring: the loop deformation with coefficient one on the single walk
`β₄ α₁ β₁ α₄`, and zero on its other rotations, is a minimal, strictly unital `A∞` structure on the
affine `D₄` zigzag algebra, with its grading and product, which is not formal, that is not `A∞`
isomorphic to the strict zigzag algebra. -/
theorem not_isFormal_zigzagLoopAInfinityAlgebra_liuWangAffineD4Walk [Nontrivial k] :
    ¬(zigzagLoopAInfinityAlgebra (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide)) _
      (fst_eq_snd_of_mem_support_single_liuWangAffineD4Walk (1 : k))).IsFormal := by
  rw [zigzagLoopAInfinityAlgebra_single_liuWangAffineD4Walk_eq]
  exact not_isFormal_zigzagLoopAInfinityAlgebra_single (by decide) (v := 1) (by decide)

end TauCeti
