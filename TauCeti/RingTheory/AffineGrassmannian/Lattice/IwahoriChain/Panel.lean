/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.Basic
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.LengthAdditive

/-!
# Lattice chains which differ in one member

Let `B` be a commutative ring, `K` a `B`-algebra with `B → K` injective, `ξ ∈ B` an element that
becomes a unit in `K`, and `L` the standard chain of lattices in `K^(n+1)`. Let `t` be a node of the
affine Dynkin diagram of `GL_(n+1)`, the affine node included, with simple reflection `s` in the
Iwahori–Weyl group and with affine root at the matrix position `(a, b)`. The lift `m_s` of `s` to a
monomial matrix fixes all members of `L` except possibly the `a`-th, which it does move if `n ≠ 0`
and `ξ` is not a unit. So two chains in relative position `s` agree in all members except possibly
the `a`-th. If `w s` is not shorter than `w`, then two chains in relative position `w` to a chain
`Φ` which agree in all members except the `a`-th are equal. If `w s` is shorter than `w`, and `Λ` is
in relative position `w` to `Φ`, then exactly one chain in relative position `s` to `Λ` is in
relative position `w s` to `Φ`.

Let `n ≠ 0`. If `ξ` generates a maximal ideal of `B`, the converse holds: two translates of `L`
which agree in all members except the `a`-th are equal or in relative position `s`. The translates
of `L` which agree with a given one in this way form its *panel* of type `t`. If one of them is in
relative position `w` to a chain `Φ`, then the others are in relative position `w` or `w s` to `Φ`.
If `w s` is longer than `w`, they are all in relative position `w s`.

Over every ring `B`, the chains in relative position `s` to `g L` are the chains `g x_t(c) m_s L`
for `c ∈ B`, where `x_t` is the root subgroup of the affine root of `t`. For `n ≠ 0`, two of them
are equal exactly when the parameters agree modulo `ξ`. For `n = 0` they do not depend on `c`.

The file `TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection` has related
results for the transpositions of adjacent indices, that is, without the affine node, and states
them with relative positions instead of common members. Two of them are special cases of the results
here.

## Main results

* `TauCeti.ProjectiveLattice.chainPosition_affineSimpleReflection`: the relative position of a
  member of the standard chain and of its translate by `m_s`.
* `TauCeti.ProjectiveLattice.HasChainPosition.apply_eq_of_ne`: chains in relative position `s` agree
  in all members except possibly one.
* `TauCeti.ProjectiveLattice.IsStandardChain.eq_or_hasChainPosition_affineSimpleReflection`: the
  converse if `ξ` generates a maximal ideal.
* `TauCeti.ProjectiveLattice.HasChainPosition.eq_of_forall_ne`: at most one member of a panel is in
  relative position `w` to a given chain, if the simple reflection does not shorten `w`.
* `TauCeti.ProjectiveLattice.HasChainPosition.existsUnique_mul_affineSimpleReflection`: if the
  simple reflection shortens `w`, exactly one chain in relative position `s` to a given one is in
  relative position `w s` to `Φ`.
* `TauCeti.ProjectiveLattice.HasChainPosition.or_mul_affineSimpleReflection` and
  `TauCeti.ProjectiveLattice.HasChainPosition.eq_or_mul_affineSimpleReflection_of_lt`: the relative
  positions of a chain and the members of a panel if `ξ` generates a maximal ideal.
* `TauCeti.ProjectiveLattice.hasChainPosition_affineSimpleReflection_smul_standardChain_iff` and
  `TauCeti.ProjectiveLattice.smul_standardChain_affineSimpleTransvection_eq_iff`: the chains in
  relative position `s` to `g L` are the chains `g x_t(c) m_s L`, and when two of them agree.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), 5–48, §2.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.5.
-/

public section

open Equiv _root_.Matrix TauCeti.GeneralLinear

namespace TauCeti.ProjectiveLattice

universe v

variable {n : ℕ} {t : Option (Fin n)}
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}

/-- The relative position of the `i`-th member of the standard chain and its translate by the lift
of a simple reflection: it vanishes unless `i` is the row `a` of the affine root, at `(a, b)`, and
then it is the difference of the standard basis vectors at `a` and `b`. -/
theorem chainPosition_affineSimpleReflection (t : Option (Fin n)) (i k : Fin (n + 1)) :
    chainPosition (affineSimpleReflection n t) i i k =
      if i = (affineSimpleRootIndex n t).1 then
        (if k = (affineSimpleRootIndex n t).1 then 1 else 0) -
          if k = (affineSimpleRootIndex n t).2 then 1 else 0
      else 0 := by
  rw [chainPosition_apply, affineSimpleReflection_right, toAdd_affineSimpleReflection_left,
    swap_inv, swap_apply_def]
  have := affineSimpleRootIndex_fst_add_one_eq_snd_or n t
  split_ifs <;> omega

/-! ### Chains which differ in one member -/

section

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {ξ : B} {hξ : IsUnit (algebraMap B K ξ)}

/-- The lift of a simple reflection fixes all members of the standard chain, except possibly the one
at the row of the affine root. -/
theorem iwahoriWeylLift_affineSimpleReflection_smul_standardChain_of_ne {i : Fin (n + 1)}
    (hi : i ≠ (affineSimpleRootIndex n t).1) :
    iwahoriWeylLift hξ.unit (affineSimpleReflection n t) • standardChain hξ i =
      standardChain hξ i := by
  rw [iwahoriWeylLift_smul_standardChain, standardChain_def]
  simp only [chainPosition_affineSimpleReflection, ite_eq_right hi, zero_add]

variable {Λ Λ' : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}

/-- Two chains in the relative position of a simple reflection agree in all members, except possibly
the one at the row of the affine root. -/
theorem HasChainPosition.apply_eq_of_ne
    (h : HasChainPosition hξ (affineSimpleReflection n t) Λ Λ') {i : Fin (n + 1)}
    (hi : i ≠ (affineSimpleRootIndex n t).1) : Λ i = Λ' i := by
  obtain ⟨g, hg, hg'⟩ := hasChainPosition_iff.1 h
  rw [← hg, ← hg', iwahoriWeylLift_affineSimpleReflection_smul_standardChain_of_ne hi]

/-- Let `n ≠ 0`. If `ξ` is not a unit, and `Λ'` is in the relative position of a simple reflection
to `Λ`, then the member of `Λ'` which differs is not contained in the corresponding member of
`Λ`. -/
theorem HasChainPosition.not_apply_le (hξ' : ¬IsUnit ξ) (hn : n ≠ 0)
    (h : HasChainPosition hξ (affineSimpleReflection n t) Λ Λ') :
    ¬Λ' (affineSimpleRootIndex n t).1 ≤ Λ (affineSimpleRootIndex n t).1 := by
  obtain ⟨g, hg, hg'⟩ := hasChainPosition_iff.1 h
  rw [← hg, ← hg', ProjectiveLattice.smul_le_smul_iff, iwahoriWeylLift_smul_standardChain,
    standardChain_def, diagonal_le_diagonal_iff hξ']
  intro h
  have := h (affineSimpleRootIndex n t).2
  simp [chainPosition_affineSimpleReflection, (affineSimpleRootIndex_fst_ne_snd hn t).symm] at this

/-- Let `(a, b)` be the position of a simple affine root with simple reflection `s`. The `a`-th
member of a chain in relative position `s` to the standard chain `L` lies between two diagonal
lattices. For `n ≠ 0` they are the intersection and the sum of `L a` and `m_s L a`. -/
theorem HasChainPosition.diagonal_le_apply_and_apply_le_diagonal
    (h : HasChainPosition hξ (affineSimpleReflection n t) (standardChain hξ) Λ) :
    diagonal (fun k ↦ if (affineSimpleRootIndex n t).1 ≤ k then 1 else 0) hξ ≤
        Λ (affineSimpleRootIndex n t).1 ∧
      Λ (affineSimpleRootIndex n t).1 ≤ diagonal (fun k ↦
        (if (affineSimpleRootIndex n t).1 < k then 1 else 0) -
          if k = (affineSimpleRootIndex n t).2 then 1 else 0) hξ := by
  obtain ⟨g, hg, hg'⟩ := hasChainPosition_iff.1 h
  -- The matrix `g` stabilizes the standard chain, and so it stabilizes both diagonal lattices.
  obtain ⟨x, hx, hxg⟩ := (forall_smul_standardChain_eq_iff (g := 1)).1 fun i ↦
    (one_smul _ _).trans (hg i).symm
  rw [inv_one, one_mul] at hxg
  rw [← hg', ← hxg, iwahoriWeylLift_smul_standardChain]
  simp only [chainPosition_affineSimpleReflection, ite_true]
  have ht := affineSimpleRootIndex_fst_add_one_eq_snd_or n t
  constructor
  · rw [← map_smul_diagonal_eq_of_monotone (hξ := hξ) (k := fun k ↦ ite _ _ _)
        (fun i j hij ↦ ?_) (fun i j ↦ ?_) hx, ProjectiveLattice.smul_le_smul_iff]
    · refine diagonal_antitone hξ fun k ↦ ?_
      dsimp only
      split_ifs <;> omega
    · dsimp only
      split_ifs <;> omega
    · split_ifs <;> omega
  · rw [← map_smul_diagonal_eq_of_monotone (hξ := hξ) (k := fun k ↦ ite _ _ _ - ite _ _ _)
        (fun i j hij ↦ ?_) (fun i j ↦ ?_) hx, ProjectiveLattice.smul_le_smul_iff]
    · refine diagonal_antitone hξ fun k ↦ ?_
      dsimp only
      split_ifs <;> omega
    · dsimp only
      split_ifs <;> omega
    · split_ifs <;> omega

/-- Let `(a, b)` be the position of a simple affine root. The difference of the indicators of
`a < k` and `a < l` is at most the one for some index `i ≠ a` in place of `a`, unless
`(l, k) = (a, b)`. -/
private theorem exists_ne_ite_lt_sub_ite_lt_le {k l : Fin (n + 1)}
    (h : ¬(l = (affineSimpleRootIndex n t).1 ∧ k = (affineSimpleRootIndex n t).2)) :
    ∃ i ≠ (affineSimpleRootIndex n t).1,
      (if (affineSimpleRootIndex n t).1 < k then 1 else 0 : ℤ) -
          (if (affineSimpleRootIndex n t).1 < l then 1 else 0) ≤
        (if i < k then 1 else 0) - if i < l then 1 else 0 := by
  have hn : n ≠ 0 := by rintro rfl; exact h ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  have := affineSimpleRootIndex_fst_add_one_eq_snd_or n t
  refine ⟨if l = (affineSimpleRootIndex n t).1 then (affineSimpleRootIndex n t).2 else l,
    by split_ifs with h; exacts [hab.symm, h], ?_⟩
  split_ifs <;> omega

/-- **The closest chain in a panel.** If the simple reflection `s` does not shorten `w` from the
right, then the member of a chain in relative position `w` to `Φ` at the row of the affine root of
`s` is determined by the other members. -/
theorem HasChainPosition.eq_of_forall_ne
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    {Φ : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ w Φ Λ) (h' : HasChainPosition hξ w Φ Λ')
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) ≤
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (w * affineSimpleReflection n t)))
    (hΛ : ∀ i ≠ (affineSimpleRootIndex n t).1, Λ i = Λ' i) : Λ = Λ' := by
  obtain rfl | hn := eq_or_ne n 0
  · -- There are no roots, and so all lengths vanish.
    exact h.eq_of_length_eq_zero h'
      ((RootPairing.Base.iwahoriWeylLength_eq_zero_iff_alcoveShift _).2 fun p ↦
        (p.property (Subsingleton.elim (α := ULift (Fin 1)) _ _)).elim)
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  obtain ⟨g, hg, hg'⟩ := hasChainPosition_iff.1 h
  obtain ⟨g', hg₁, hg₁'⟩ := hasChainPosition_iff.1 h'
  -- The matrices `g` and `g'` differ by a matrix `x` that is upper triangular modulo `ξ`, and the
  -- members at `i` agree if and only if `x` stabilizes `m_w L i`, a condition on its entries.
  obtain ⟨x, hx, hxg⟩ := forall_smul_standardChain_eq_iff.1 fun i ↦ (hg i).trans (hg₁ i).symm
  obtain rfl : g' = g * GeneralLinearGroup.map (algebraMap B K) x := by rw [hxg]; group
  have key (i : Fin (n + 1)) : Λ i = Λ' i ↔ ∀ k l, ξ ^ ((if i < w.right⁻¹ k then 1 else 0) -
      (w.left k).toAdd - ((if i < w.right⁻¹ l then 1 else 0) - (w.left l).toAdd)).toNat ∣
        x k l := by
    rw [← hg', ← hg₁', mul_smul, smul_left_cancel_iff, iwahoriWeylLift_smul_standardChain, eq_comm,
      map_smul_diagonal_eq_iff]
    simp only [mem_diagonalLatticeStabilizer, mem_diagonalLatticeSubalgebra, chainPosition_apply,
      sub_add_cancel]
  refine funext fun i ↦ ?_
  obtain rfl | hi := eq_or_ne i (affineSimpleRootIndex n t).1
  swap
  · exact hΛ i hi
  refine (key _).2 fun k l ↦ ?_
  by_cases hkl : w.right⁻¹ l = (affineSimpleRootIndex n t).1 ∧
      w.right⁻¹ k = (affineSimpleRootIndex n t).2
  · -- The entry at the position opposite to the affine root: here the length of `w s` enters.
    have hw' := alcoveShift_inv_nonneg_of_iwahoriWeylLength_lt.{v} (t := t) (w := w)
      (by have := iwahoriWeylLength_mul_affineSimpleReflection_eq_or.{v} hn t w; omega)
      (p := ⟨(.up (affineSimpleRootIndex n t).1, .up (affineSimpleRootIndex n t).2),
        by simpa using hab⟩) rfl
    rw [← map_inv, alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv] at hw'
    have hinv (m : Fin (n + 1)) : (w⁻¹.left m).toAdd = -(w.left (w.right m)).toAdd := by simp
    simp only [SemidirectProduct.inv_right, ← Perm.inv_def, inv_inv, hinv,
      ← Perm.inv_eq_iff_eq.1 hkl.1, ← Perm.inv_eq_iff_eq.1 hkl.2] at hw'
    rw [hkl.1, hkl.2, ite_eq_right (lt_irrefl _)]
    refine pow_toNat_dvd_apply_of_mem_upperTriangularCongruenceSubgroup hx ?_
    split_ifs at hw' ⊢ <;> omega
  · -- Every other entry is constrained at least as much by another member.
    obtain ⟨i, hi, h⟩ := exists_ne_ite_lt_sub_ite_lt_le hkl
    exact (pow_dvd_pow ξ (by omega)).trans ((key i).1 (hΛ i hi) k l)

/-- **The chain closest to `Φ`.** If `Φ` and `Λ` are in relative position `w`, and the simple
reflection `s` shortens `w` from the right, then exactly one chain in relative position `s` to `Λ`
is in relative position `w s` to `Φ`.
`TauCeti.ProjectiveLattice.HasChainPosition.existsUnique_of_length_mul_eq` is the generalization to
all relative positions `x y` with `ℓ(x y) = ℓ(x) + ℓ(y)`. -/
theorem HasChainPosition.existsUnique_mul_affineSimpleReflection
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    {Φ : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ w Φ Λ)
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (w * affineSimpleReflection n t)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w)) :
    ∃! Λ', HasChainPosition hξ (affineSimpleReflection n t) Λ Λ' ∧
      HasChainPosition hξ (w * affineSimpleReflection n t) Φ Λ' := by
  have hws : w * affineSimpleReflection n t * affineSimpleReflection n t = w := by
    rw [mul_assoc, affineSimpleReflection_mul_self, mul_one]
  obtain ⟨Λ₀, h₀, hs₀⟩ := (hws.symm ▸ h).exists_of_mul
  rw [← hasChainPosition_inv_iff, inv_affineSimpleReflection] at hs₀
  exact ⟨Λ₀, ⟨hs₀, h₀⟩, fun Λ' ⟨hs, h'⟩ ↦ h'.eq_of_forall_ne h₀ (by rw [hws]; exact hw.le)
    fun i hi ↦ (hs.apply_eq_of_ne hi).symm.trans (hs₀.apply_eq_of_ne hi)⟩

/-- The root subgroup of a simple affine root stabilizes the standard chain. -/
@[simp]
theorem affineSimpleTransvection_smul_standardChain (t : Option (Fin n)) (c : B)
    (i : Fin (n + 1)) :
    affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K c) • standardChain hξ i =
      standardChain hξ i := by
  rw [← map_affineSimpleTransvection]
  exact forall_map_smul_standardChain_eq_iff_mem.2
    (affineSimpleTransvection_mem_upperTriangularCongruenceSubgroup t ξ c) i

/-- Let `n ≠ 0`, and let `(a, b)` be the position of a simple affine root with simple reflection
`s`. A matrix in `GL_(n+1)(B)` which is upper triangular modulo `ξ` stabilizes the chain `m_s L`
exactly when its entry `(a, b)` is divisible by `ξ`, and by `ξ ^ 2` for the affine node. -/
private theorem forall_map_smul_iwahoriWeylLift_smul_standardChain_eq_iff (hn : n ≠ 0)
    {x : GL (Fin (n + 1)) B}
    (hx : x ∈ upperTriangularCongruenceSubgroup (Fin (n + 1)) (Ideal.span {ξ})) :
    (∀ i : Fin (n + 1), GeneralLinearGroup.map (algebraMap B K) x •
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t) • standardChain hξ i =
          iwahoriWeylLift hξ.unit (affineSimpleReflection n t) • standardChain hξ i) ↔
      (if (affineSimpleRootIndex n t).1 < (affineSimpleRootIndex n t).2 then ξ else ξ * ξ) ∣
        x.val (affineSimpleRootIndex n t).1 (affineSimpleRootIndex n t).2 := by
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  have ht := affineSimpleRootIndex_fst_add_one_eq_snd_or n t
  have key : GeneralLinearGroup.map (algebraMap B K) x •
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t) •
          standardChain hξ (affineSimpleRootIndex n t).1 =
      iwahoriWeylLift hξ.unit (affineSimpleReflection n t) •
          standardChain hξ (affineSimpleRootIndex n t).1 ↔ ∀ k l,
      ξ ^ (((if k = (affineSimpleRootIndex n t).1 then 1 else 0) -
            (if k = (affineSimpleRootIndex n t).2 then 1 else 0) +
            if (affineSimpleRootIndex n t).1 < k then 1 else 0) -
          ((if l = (affineSimpleRootIndex n t).1 then 1 else 0) -
            (if l = (affineSimpleRootIndex n t).2 then 1 else 0) +
            if (affineSimpleRootIndex n t).1 < l then 1 else 0) : ℤ).toNat ∣ x k l := by
    rw [iwahoriWeylLift_smul_standardChain, map_smul_diagonal_eq_iff]
    simp only [mem_diagonalLatticeStabilizer, mem_diagonalLatticeSubalgebra,
      chainPosition_affineSimpleReflection, ite_true]
  constructor
  · intro h
    have h := key.1 (h _) (affineSimpleRootIndex n t).1 (affineSimpleRootIndex n t).2
    obtain hlt | hlt := hab.lt_or_gt <;>
      simpa [hab, hab.symm, hlt, hlt.not_gt, pow_two] using h
  · intro h i
    obtain rfl | hi := eq_or_ne i (affineSimpleRootIndex n t).1
    swap
    · rw [iwahoriWeylLift_affineSimpleReflection_smul_standardChain_of_ne hi,
        forall_map_smul_standardChain_eq_iff_mem.2 hx]
    refine key.2 fun k l ↦ ?_
    by_cases hkl : k = (affineSimpleRootIndex n t).1 ∧ l = (affineSimpleRootIndex n t).2
    · obtain ⟨rfl, rfl⟩ := hkl
      obtain hlt | hlt := hab.lt_or_gt <;>
        simpa [hab, hab.symm, hlt, hlt.not_gt, pow_two] using h
    · -- Every other entry is constrained at most as much as by `hx`.
      refine pow_toNat_dvd_apply_of_mem_upperTriangularCongruenceSubgroup hx ?_
      split_ifs <;> omega

/-- **The chains in the relative position of a simple reflection to `g L`** are the chains
`g x_t(c) m_s L` for `c ∈ B`, for the root subgroup `x_t` of a simple affine root and its simple
reflection `s`. -/
theorem hasChainPosition_affineSimpleReflection_smul_standardChain_iff
    {g : GL (Fin (n + 1)) K} :
    HasChainPosition hξ (affineSimpleReflection n t) (fun i ↦ g • standardChain hξ i) Λ ↔
      ∃ c : B, Λ = fun i ↦ (g * affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K c) *
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t)) • standardChain hξ i := by
  constructor
  swap
  · rintro ⟨c, rfl⟩
    exact hasChainPosition_iff.2
      ⟨g * affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K c),
        fun i ↦ by rw [mul_smul, affineSimpleTransvection_smul_standardChain],
        fun _ ↦ (mul_smul ..).symm⟩
  intro h
  obtain ⟨h', hg, hΛ⟩ := hasChainPosition_iff.1 h
  obtain rfl | hn := eq_or_ne n 0
  · refine ⟨0, funext fun i ↦ ?_⟩
    rw [← hΛ, affineSimpleReflection_zero, map_one, one_smul, hg]
    simp
  -- The chain is `g y m_s L` for a matrix `y` in the stabilizer of `L`.
  obtain ⟨y, hy, hyh⟩ := forall_smul_standardChain_eq_iff.1 fun i ↦ (hg i).symm
  obtain rfl : h' = g * GeneralLinearGroup.map (algebraMap B K) y := by rw [hyh]; group
  -- The entry of `y` at the affine root is `δ z`, and its entry `(b, b)` has the inverse `r`
  -- modulo `ξ`.
  obtain ⟨z, hz⟩ :
      (if (affineSimpleRootIndex n t).1 < (affineSimpleRootIndex n t).2 then 1 else ξ) ∣
        y.val (affineSimpleRootIndex n t).1 (affineSimpleRootIndex n t).2 := by
    split_ifs with hlt
    · exact one_dvd _
    · exact Ideal.mem_span_singleton.1 <| mem_upperTriangularCongruenceSubgroup_iff.1 hy <|
        (affineSimpleRootIndex_fst_ne_snd hn t).lt_or_gt.resolve_left hlt
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {ξ})
    ((UpperTriangularCongruenceSubgroup.diag _ ⟨y, hy⟩ (affineSimpleRootIndex n t).2)⁻¹ : (_)ˣ)
  have hr : ξ ∣ 1 - r * y.val (affineSimpleRootIndex n t).2 (affineSimpleRootIndex n t).2 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_one, map_mul, hr,
      ← UpperTriangularCongruenceSubgroup.diag_apply_val ⟨y, hy⟩, Units.inv_mul]
  refine ⟨z * r, funext fun i ↦ ?_⟩
  have hmem := mul_mem
    (affineSimpleTransvection_mem_upperTriangularCongruenceSubgroup t ξ (-(z * r))) hy
  have := (forall_map_smul_iwahoriWeylLift_smul_standardChain_eq_iff (hξ := hξ) (t := t) hn
    hmem).2 ?_ i
  · rw [map_mul, mul_smul, map_affineSimpleTransvection, map_neg, ← affineSimpleTransvection_inv,
      inv_smul_eq_iff] at this
    rw [← hΛ, mul_smul, mul_smul, mul_smul, this]
  · rw [affineSimpleTransvection_of_ne_zero _ _ _ hn, ← col_apply (Units.val _)]
    simp only [Units.val_mul, col_mul_eq_mulVec_col, transvectionUnit_mulVec]
    simp only [Function.update_self, col_apply, hz]
    obtain ⟨q, hq⟩ := hr
    split_ifs
    · exact ⟨z * q, by linear_combination z * hq⟩
    · exact ⟨z * q, by linear_combination ξ * z * hq⟩

/-- **The parameter of a chain in a panel.** For `n ≠ 0` and the root subgroup `x_t` of a simple
affine root, the chains `g x_t(c) m_s L` and `g x_t(d) m_s L` agree exactly when `c` and `d` agree
modulo `ξ`. -/
theorem smul_standardChain_affineSimpleTransvection_eq_iff (hn : n ≠ 0)
    {g : GL (Fin (n + 1)) K} {c d : B} :
    ((fun i : Fin (n + 1) ↦ (g * affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K c) *
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t)) • standardChain hξ i) = fun i ↦
      (g * affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K d) *
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t)) • standardChain hξ i) ↔
      ξ ∣ d - c := by
  have hX : affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K d) =
      affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K c) *
        GeneralLinearGroup.map (algebraMap B K) (affineSimpleTransvection t ξ (d - c)) := by
    rw [map_affineSimpleTransvection, ← affineSimpleTransvection_add, ← map_add, add_sub_cancel]
  have hreg : ξ * ξ ∣ ξ * (d - c) ↔ ξ ∣ d - c :=
    (isRegular_iff_mem_nonZeroDivisors.2 <| mem_nonZeroDivisors_of_injective
      (FaithfulSMul.algebraMap_injective B K) hξ.mem_nonZeroDivisors).left.dvd_cancel_left
  simp only [hX, funext_iff, mul_smul, smul_left_cancel_iff]
  simp only [eq_comm (a := iwahoriWeylLift _ _ • _)]
  rw [forall_map_smul_iwahoriWeylLift_smul_standardChain_eq_iff hn
      (affineSimpleTransvection_mem_upperTriangularCongruenceSubgroup t ξ _),
    affineSimpleTransvection_of_ne_zero _ _ _ hn, coe_transvectionUnit_apply_same]
  split_ifs
  exacts [.rfl, hreg]

/-- If the simple reflection of the node `t` lengthens `w` from the right, then the conjugate by
`m_w` of an element of the root subgroup of `t` stabilizes the standard chain. -/
theorem iwahoriWeylLift_mul_affineSimpleTransvection_mul_inv_smul_standardChain
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (w * affineSimpleReflection n t)))
    (c : B) (i : Fin (n + 1)) :
    (iwahoriWeylLift hξ.unit w * affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K c) *
        (iwahoriWeylLift hξ.unit w)⁻¹) • standardChain hξ i = standardChain hξ i := by
  obtain ⟨x, hx, h⟩ :=
    iwahoriWeylLift_mul_affineSimpleTransvection_mul_inv_mem_map_upperTriangularCongruenceSubgroup
      hξ.unit_spec hw c
  rw [← h, forall_map_smul_standardChain_eq_iff_mem.2 hx]

/-- The case `n = 0` of
`TauCeti.ProjectiveLattice.affineSimpleTransvection_mul_smul_standardChain_le`. Then `ξ` is a unit,
and all diagonal lattices agree. -/
private theorem standardChain_le_of_apply_eq {M : ProjectiveLattice B K (Fin 1 → K)}
    {k : Fin 1 → ℤ} (hM : diagonal k hξ ≤ M) {v : Fin 1 → K} {a b i : Fin 1} {c : B}
    (hvb : v b = (hξ.unit ^ ((if a < b then 1 else 0) - 1 : ℤ) : Kˣ))
    (hva : v a = algebraMap B K c) : standardChain hξ i ≤ M := by
  obtain rfl := Subsingleton.elim a b
  have hξ' : IsUnit ξ := isUnit_of_dvd_one <| by
    simpa using ((FaithfulSMul.algebraMap_injective B K).val_inv_zpow_mul_algebraMap_mem_range_iff
      hξ.unit_spec.symm 1 1).1 ⟨c, by simpa [← hva] using hvb⟩
  have hξ₀ : Associated ξ (ξ ^ 0) := by simpa [associated_one_iff_isUnit] using hξ'
  rw [standardChain_def, diagonal_eq_diagonal_nsmul_of_associated_pow hξ₀ _ hξ hξ]
  rw [diagonal_eq_diagonal_nsmul_of_associated_pow hξ₀ _ hξ hξ] at hM
  simpa using hM

/-- **Recovering the parameter from a vector.** Let `s` be the simple reflection of `t`, with affine
root at `(a, b)`. Let `M` be a lattice which contains the smaller one of the two diagonal lattices
in `TauCeti.ProjectiveLattice.HasChainPosition.diagonal_le_apply_and_apply_le_diagonal`, and a
vector `v` of the larger one. If the `b`-th coordinate of `v` is the power of `ξ` in `hvb`, then `M`
contains the translate `x_t(d) m_s L a`, where `d` modulo `ξ` is the `a`-th coordinate of `v`. For
`n ≠ 0` the two diagonal lattices are the intersection and the sum of `L a` and `m_s L a`, and the
power of `ξ` is the one which generates the `b`-th coordinates of `m_s L a`. The matrix `x_t(d)` is
`TauCeti.GeneralLinear.affineSimpleTransvection`. -/
theorem affineSimpleTransvection_mul_smul_standardChain_le
    {M : ProjectiveLattice B K (Fin (n + 1) → K)}
    (hM : diagonal (fun k ↦ if (affineSimpleRootIndex n t).1 ≤ k then 1 else 0) hξ ≤ M)
    {v : Fin (n + 1) → K} (hv : v ∈ M) (hvN : v ∈ diagonal (fun k ↦
        (if (affineSimpleRootIndex n t).1 < k then 1 else 0) -
          if k = (affineSimpleRootIndex n t).2 then 1 else 0) hξ) {c : B}
    (hvb : v (affineSimpleRootIndex n t).2 = (hξ.unit ^
      ((if (affineSimpleRootIndex n t).1 < (affineSimpleRootIndex n t).2 then 1 else 0) - 1 : ℤ) :
        Kˣ))
    (hva : v (affineSimpleRootIndex n t).1 = algebraMap B K c) {d : B} (hd : ξ ∣ d - c) :
    (affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K d) *
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t)) •
          standardChain hξ (affineSimpleRootIndex n t).1 ≤ M := by
  obtain rfl | hn := eq_or_ne n 0
  · simpa using standardChain_le_of_apply_eq hM hvb hva
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  obtain ⟨r, hr⟩ := hd
  intro x hx
  -- Write `x = x_t(d) x'` with `x'` in the diagonal lattice `m_s L_a`.
  rw [affineSimpleTransvection_of_ne_zero _ _ _ hn, mul_smul, ← SetLike.mem_coe, coe_GL_smul] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  rw [SetLike.mem_coe, iwahoriWeylLift_smul_standardChain, mem_diagonal] at hx
  choose w hw using hx
  choose v' hv' using mem_diagonal.1 hvN
  simp only [chainPosition_affineSimpleReflection, ite_true] at hw
  beta_reduce
  rw [transvectionUnit_mulVec,
    ← sub_add_cancel (Function.update x _ _) (w (affineSimpleRootIndex n t).2 • v)]
  refine add_mem (hM (mem_diagonal.2 fun k ↦ ?_)) (M.toSubmodule.smul_mem _ hv)
  have hwk := hw k
  have hwb := hw (affineSimpleRootIndex n t).2
  have hwa := hw (affineSimpleRootIndex n t).1
  have hvk := hv' k
  generalize (affineSimpleRootIndex n t).1 = a, (affineSimpleRootIndex n t).2 = b at *
  rw [Pi.sub_apply, Pi.smul_apply, Algebra.smul_def]
  have hu : algebraMap B K ξ * (hξ.unit⁻¹ : Kˣ) = 1 := hξ.mul_val_inv
  obtain rfl | hka := eq_or_ne k a
  · rw [Function.update_self, hva, hwa, hwb]
    refine ⟨w k + w b * r, ?_⟩
    obtain rfl : d = c + ξ * r := by rw [← hr]; ring
    by_cases hkb : k < b
    · simp only [hkb, hab, hab.symm, ite_true, ite_false, lt_self_iff_false, le_refl, sub_zero,
        zero_sub, add_zero, neg_add_cancel, zpow_zero, zpow_one, Units.val_one, IsUnit.unit_spec,
        one_mul, map_add, map_mul]
      ring
    · simp only [hkb, hab, hab.symm, ite_true, ite_false, lt_self_iff_false, le_refl, sub_zero,
        zero_sub, add_zero, zpow_one, _root_.zpow_neg, IsUnit.unit_spec, map_add, map_mul]
      linear_combination (algebraMap B K (w b) *
        (algebraMap B K c + algebraMap B K ξ * algebraMap B K r)) * hu
  rw [Function.update_of_ne hka]
  obtain rfl | hkb := eq_or_ne k b
  · refine ⟨0, ?_⟩
    rw [hvb, hwk]
    simp [hka, neg_add_eq_sub, mul_comm]
  · refine ⟨w k - w b * v' k, ?_⟩
    have : a < k ↔ a ≤ k := ⟨le_of_lt, fun h ↦ h.lt_of_ne hka.symm⟩
    rw [hwk, hvk]
    simp only [this, hka, hkb, ite_false, sub_zero, zero_add, map_sub, map_mul]
    ring

/-- Let `n ≠ 0`, and let `(a, b)` be the position of a simple affine root. The entries `(a, a)` and
`(b, a)` of a matrix which stabilizes all members of the standard chain except possibly the `a`-th
are integral, up to a factor `ξ⁻¹` in the entry `(b, a)` for the affine node. If the integral part
of the latter entry is divisible by `ξ`, then the matrix also stabilizes the `a`-th member. -/
private theorem exists_apply_eq_of_forall_ne_smul_standardChain_eq (hn : n ≠ 0)
    {x : GL (Fin (n + 1)) K}
    (h : ∀ i ≠ (affineSimpleRootIndex n t).1, x • standardChain hξ i = standardChain hξ i) :
    ∃ e z : B,
      x.val (affineSimpleRootIndex n t).1 (affineSimpleRootIndex n t).1 = algebraMap B K e ∧
      x.val (affineSimpleRootIndex n t).2 (affineSimpleRootIndex n t).1 =
        (hξ.unit ^ (if (affineSimpleRootIndex n t).2 < (affineSimpleRootIndex n t).1
          then -1 else 0 : ℤ) : Kˣ) * algebraMap B K z ∧
      (ξ ∣ z → ∀ i : Fin (n + 1), x • standardChain hξ i = standardChain hξ i) := by
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  -- Conjugation by `d` carries the `b`-th member to the standard lattice, so that `d⁻¹ x d` is the
  -- image of an integral matrix `y`.
  set d : Fin (n + 1) → Kˣ :=
    fun k ↦ hξ.unit ^ (if (affineSimpleRootIndex n t).2 < k then 1 else 0 : ℤ) with hd
  have hL (i : Fin (n + 1)) : standardChain hξ i = GeneralLinearGroup.diagonal d •
      diagonal (fun k ↦ (if i < k then 1 else 0) -
        if (affineSimpleRootIndex n t).2 < k then 1 else 0) hξ := by
    rw [standardChain_def, hd, diagGL_smul_diagonal]
    exact congrArg (diagonal · hξ) (funext fun k ↦ (add_sub_cancel ..).symm)
  have hy : (GeneralLinearGroup.diagonal d)⁻¹ * x * GeneralLinearGroup.diagonal d ∈
      MulAction.stabilizer (GL (Fin (n + 1)) K) (standard B K (Fin (n + 1))) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff, hd,
      diagGL_smul_standard, ← standardChain_def, h _ hab.symm]
  rw [stabilizer_standard] at hy
  obtain ⟨y, hy⟩ := hy
  have key (i : Fin (n + 1)) : x • standardChain hξ i = standardChain hξ i ↔ ∀ k l,
      ξ ^ ((if i < k then 1 else 0) - (if (affineSimpleRootIndex n t).2 < k then 1 else 0) -
        ((if i < l then 1 else 0) - if (affineSimpleRootIndex n t).2 < l then 1 else 0) :
          ℤ).toNat ∣ y k l := by
    rw [hL, ← inv_smul_eq_iff, ← mul_smul, ← mul_smul, ← hy, map_smul_diagonal_eq_iff]
    simp only [mem_diagonalLatticeStabilizer, mem_diagonalLatticeSubalgebra]
  have hentry (k l) : x.val k l = d k * algebraMap B K (y k l) * ((d l)⁻¹ : Kˣ) := by
    rw [← GeneralLinearGroup.map_apply, hy, diagGL_inv_mul_mul_apply]
    simp [mul_assoc]
  refine ⟨y.val (affineSimpleRootIndex n t).1 (affineSimpleRootIndex n t).1,
    y.val (affineSimpleRootIndex n t).2 (affineSimpleRootIndex n t).1,
    (hentry _ _).trans ?_, (hentry _ _).trans ?_, fun hz i ↦ ?_⟩
  · rw [mul_right_comm, Units.mul_inv, one_mul]
  · by_cases hba : (affineSimpleRootIndex n t).2 < (affineSimpleRootIndex n t).1 <;>
      simp [hd, hba, mul_comm]
  obtain rfl | hi := eq_or_ne i (affineSimpleRootIndex n t).1
  swap
  · exact h i hi
  refine (key _).2 fun k l ↦ ?_
  by_cases hkl : l = (affineSimpleRootIndex n t).1 ∧ k = (affineSimpleRootIndex n t).2
  · obtain ⟨rfl, rfl⟩ := hkl
    refine (pow_dvd_pow ξ (n := 1) ?_).trans ((pow_one ξ).symm ▸ hz)
    split_ifs <;> omega
  · -- Every other entry is constrained at least as much by another member.
    obtain ⟨i, hi, h'⟩ := exists_ne_ite_lt_sub_ite_lt_le hkl
    exact (pow_dvd_pow ξ (by omega)).trans ((key i).1 (h i hi) k l)

omit [FaithfulSMul B K] in
/-- Left multiplication of a matrix `x` by the lift `m_s` of a simple reflection and by an element
of its root subgroup, at the entry `(b, a)` opposite to the affine root. -/
private theorem iwahoriWeylLift_mul_affineSimpleTransvection_mul_apply (hn : n ≠ 0)
    (x : GL (Fin (n + 1)) K) (c : K) :
    (iwahoriWeylLift hξ.unit (affineSimpleReflection n t) *
        (affineSimpleTransvection t (algebraMap B K ξ) c * x)).val
          (affineSimpleRootIndex n t).2 (affineSimpleRootIndex n t).1 =
      (hξ.unit ^ (if (affineSimpleRootIndex n t).2 < (affineSimpleRootIndex n t).1
          then -1 else 0 : ℤ) : Kˣ) *
        (x.val (affineSimpleRootIndex n t).1 (affineSimpleRootIndex n t).1 +
          (if (affineSimpleRootIndex n t).1 < (affineSimpleRootIndex n t).2
            then c else algebraMap B K ξ * c) *
              x.val (affineSimpleRootIndex n t).2 (affineSimpleRootIndex n t).1) := by
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  rw [← col_apply (Units.val _)]
  simp only [Units.val_mul, col_mul_eq_mulVec_col, iwahoriWeylLift_mulVec_apply,
    affineSimpleTransvection_of_ne_zero _ _ _ hn, transvectionUnit_mulVec]
  -- The simple reflection moves the row `a` to the row `b`.
  simp only [affineSimpleReflection_right, swap_inv, swap_apply_right, Function.update_self,
    toAdd_affineSimpleReflection_left, col_apply]
  obtain hlt | hlt := hab.lt_or_gt <;> simp [hlt, hlt.not_gt, hab.symm]

/-- **Chains which agree in all members but one.** Let `ξ` generate a maximal ideal, and let
`n ≠ 0`. Two translates of the standard chain which agree in all members except the one which the
simple reflection `s` moves are equal or in relative position `s`. For `n = 0` the chains have only
one member, and the hypothesis is empty. -/
theorem IsStandardChain.eq_or_hasChainPosition_affineSimpleReflection (hΛ : IsStandardChain hξ Λ)
    (hΛ' : IsStandardChain hξ Λ') (hmax : (Ideal.span {ξ}).IsMaximal) (hn : n ≠ 0)
    (h : ∀ i ≠ (affineSimpleRootIndex n t).1, Λ i = Λ' i) :
    Λ = Λ' ∨ HasChainPosition hξ (affineSimpleReflection n t) Λ Λ' := by
  obtain ⟨g, hg⟩ := isStandardChain_iff.1 hΛ
  obtain ⟨g', hg'⟩ := isStandardChain_iff.1 hΛ'
  obtain ⟨x, rfl⟩ : ∃ x, g' = g * x := ⟨g⁻¹ * g', (mul_inv_cancel_left g g').symm⟩
  have hx (i) (hi : i ≠ (affineSimpleRootIndex n t).1) :
      x • standardChain hξ i = standardChain hξ i :=
    smul_left_cancel g <| by rw [← mul_smul, hg', hg, h i hi]
  obtain ⟨e, z, he, hz, hxz⟩ := exists_apply_eq_of_forall_ne_smul_standardChain_eq hn hx
  by_cases hzξ : ξ ∣ z
  · exact .inl <| funext fun i ↦ by rw [← hg, ← hg', mul_smul, hxz hzξ]
  -- Otherwise `z` is a unit modulo `ξ`, with inverse `r`, and `ξ` divides `e - c z` for `c = r e`.
  obtain ⟨r, q, hq, hrq⟩ := hmax.exists_inv (mt Ideal.mem_span_singleton.1 hzξ)
  set X := affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K (r * e)) with hX
  refine .inr (hasChainPosition_iff.2 ⟨g * X, fun i ↦ ?_, fun i ↦ ?_⟩)
  · rw [mul_smul, hX, affineSimpleTransvection_smul_standardChain, hg]
  -- The matrix `m_s⁻¹ x_t(c)⁻¹ x` stabilizes the standard chain.
  have hm : (iwahoriWeylLift hξ.unit (affineSimpleReflection n t))⁻¹ =
      iwahoriWeylLift hξ.unit (affineSimpleReflection n t) := by
    rw [← map_inv, inv_affineSimpleReflection]
  obtain ⟨-, z', -, hz', hstab⟩ := exists_apply_eq_of_forall_ne_smul_standardChain_eq (hξ := hξ)
    (t := t) hn (x := iwahoriWeylLift hξ.unit (affineSimpleReflection n t) * (X⁻¹ * x))
      fun i hi ↦ by
    rw [mul_smul, mul_smul, hx i hi, inv_smul_eq_iff.2
        (affineSimpleTransvection_smul_standardChain t (r * e) i).symm,
      iwahoriWeylLift_affineSimpleReflection_smul_standardChain_of_ne hi]
  suffices hz₀ : ξ ∣ z' by
    rw [← hg', mul_smul, mul_smul, smul_left_cancel_iff, ← eq_inv_smul_iff, ← hm, inv_smul_eq_iff]
    simpa only [mul_smul] using (hstab hz₀ i).symm
  rw [hX, affineSimpleTransvection_inv,
    iwahoriWeylLift_mul_affineSimpleTransvection_mul_apply hn, Units.mul_right_inj, he, hz] at hz'
  obtain rfl : z' = e - r * e * z := FaithfulSMul.algebraMap_injective B K <| by
    rw [← hz', map_sub, map_mul _ _ z]
    obtain hlt | hlt := (affineSimpleRootIndex_fst_ne_snd hn t).lt_or_gt
    · simp only [hlt, hlt.not_gt, ite_true, ite_false, _root_.zpow_zero, Units.val_one]
      ring
    · simp only [hlt, hlt.not_gt, ite_true, ite_false, _root_.zpow_neg_one]
      linear_combination -(algebraMap B K (r * e) * algebraMap B K z) * hξ.mul_val_inv
  rw [show e - r * e * z = e * q by linear_combination -e * hrq]
  exact (Ideal.mem_span_singleton.1 hq).mul_left e

/-- **The other chains in the panel of a closest chain.** Let `ξ` generate a maximal ideal. If the
simple reflection `s` lengthens `w` from the right, `Λ` is in relative position `w` to `Φ`, and `Λ'`
is a translate of the standard chain which agrees with `Λ` in all members except the one which `s`
moves, then `Λ'` is `Λ` or in relative position `w s` to `Φ`. -/
theorem HasChainPosition.eq_or_mul_affineSimpleReflection_of_lt
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    (h : HasChainPosition hξ w Φ Λ) (hΛ' : IsStandardChain hξ Λ')
    (hmax : (Ideal.span {ξ}).IsMaximal)
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (w * affineSimpleReflection n t)))
    (hΛ : ∀ i ≠ (affineSimpleRootIndex n t).1, Λ i = Λ' i) :
    Λ = Λ' ∨ HasChainPosition hξ (w * affineSimpleReflection n t) Φ Λ' :=
  have hn : n ≠ 0 := by rintro rfl; simp at hw
  (h.isStandardChain_right.eq_or_hasChainPosition_affineSimpleReflection hΛ' hmax hn hΛ).imp_right
    fun hs ↦ h.mul_of_length_mul_eq hs (iwahoriWeylLength_mul_affineSimpleReflection_of_lt hw)

/-- **The relative positions of the chains in a panel.** Let `ξ` generate a maximal ideal, and let
`n ≠ 0`. If `Λ` is in relative position `w` to `Φ`, and `Λ'` is a translate of the standard chain
which agrees with `Λ` in all members except the one which the simple reflection `s` moves, then `Λ'`
is in relative position `w` or `w s` to `Φ`. -/
theorem HasChainPosition.or_mul_affineSimpleReflection (h : HasChainPosition hξ w Φ Λ)
    (hΛ' : IsStandardChain hξ Λ') (hmax : (Ideal.span {ξ}).IsMaximal) (hn : n ≠ 0)
    (hΛ : ∀ i ≠ (affineSimpleRootIndex n t).1, Λ i = Λ' i) :
    HasChainPosition hξ w Φ Λ' ∨ HasChainPosition hξ (w * affineSimpleReflection n t) Φ Λ' := by
  classical
  obtain hw | hw := iwahoriWeylLength_mul_affineSimpleReflection_eq_or.{0} hn t w
  · obtain rfl | h' := h.eq_or_mul_affineSimpleReflection_of_lt hΛ' hmax (by omega) hΛ
    exacts [.inl h, .inr h']
  · -- Compare with a chain in relative position `w s` to `Φ`.
    have hws : w * affineSimpleReflection n t * affineSimpleReflection n t = w := by
      rw [mul_assoc, affineSimpleReflection_mul_self, mul_one]
    obtain ⟨Λ₀, ⟨hs₀, h₀⟩, -⟩ := h.existsUnique_mul_affineSimpleReflection (t := t) (by omega)
    obtain rfl | h' := h₀.eq_or_mul_affineSimpleReflection_of_lt (t := t) hΛ' hmax
      (by rw [hws]; omega) fun i hi ↦ (hs₀.apply_eq_of_ne hi).symm.trans (hΛ i hi)
    exacts [.inr h₀, .inl (hws ▸ h')]

end

end TauCeti.ProjectiveLattice
