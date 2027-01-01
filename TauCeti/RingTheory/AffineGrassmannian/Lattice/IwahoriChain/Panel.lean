/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.LengthAdditive
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection

/-!
# Lattice chains which differ in one member

Let `B` be a commutative ring, `K` a `B`-algebra with `B → K` injective, `ξ ∈ B` an element that
becomes a unit in `K`, and `L` the standard chain of lattices in `K^(n+1)`. Let `t` be a node of the
affine Dynkin diagram of `GL_(n+1)`, the affine node included, with simple reflection `s` in the
Iwahori–Weyl group and with affine root at the matrix position `(a, b)`. The lift `m_s` of `s` to a
monomial matrix fixes all members of `L` except the `a`-th. So two chains in relative position `s`
agree in all members except the `a`-th.

Over a discrete valuation ring with uniformizer `ξ` the converse holds: for `n ≠ 0`, two translates
of `L` which agree in all members except the `a`-th are equal or in relative position `s`. The
chains which agree with a given one in this way form its *panel* of type `t`. If one of them is in
relative position `w` to a chain `Φ`, then the others are in relative position `w` or `w s` to `Φ`.
If `w s` is longer than `w`, there is only one of them in relative position `w`.

Over a general ring, the chains in relative position `s` to `g L` include the chains
`g x_t(c) m_s L` for `c ∈ B`, where `x_t` is the root subgroup of the affine root of `t`. Two of
them are equal exactly when the parameters agree modulo `ξ`.

The file `TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection` has related
results for the transpositions of adjacent indices, that is, without the affine node, and
describes them by relative positions instead of common members.

## Main results

* `TauCeti.ProjectiveLattice.chainPosition_affineSimpleReflection`: the relative position of a
  member of the standard chain and of its translate by `m_s`.
* `TauCeti.ProjectiveLattice.HasChainPosition.apply_eq_of_ne`: chains in relative position `s` agree
  in all members but one.
* `TauCeti.ProjectiveLattice.IsStandardChain.eq_or_hasChainPosition_affineSimpleReflection`: the
  converse over a discrete valuation ring.
* `TauCeti.ProjectiveLattice.HasChainPosition.or_mul_affineSimpleReflection` and
  `TauCeti.ProjectiveLattice.HasChainPosition.eq_of_forall_ne`: the relative positions of a chain
  and the members of a panel.
* `TauCeti.ProjectiveLattice.hasChainPosition_smul_affineSimpleTransvection` and
  `TauCeti.ProjectiveLattice.smul_standardChain_affineSimpleTransvection_eq_iff`: the chains
  `g x_t(c) m_s L`, and when two of them agree.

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

/-! ### The elements of the Iwahori–Weyl group which fix all members but one -/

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
    swap_inv]
  cases t with
  | none =>
    simp only [affineSimpleRootIndex_none, swap_apply_def, Fin.ext_iff, Fin.lt_def,
      Fin.val_zero, Fin.val_last, apply_ite Fin.val]
    split_ifs <;> omega
  | some j =>
    simp only [affineSimpleRootIndex_some, swap_apply_def, Fin.ext_iff, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
    split_ifs <;> omega

/-- The combinatorial core of
`TauCeti.ProjectiveLattice.eq_one_or_eq_affineSimpleReflection_of_forall_chainPosition_eq_zero`.
Here `(a, b)` is the position of a simple affine root. If the indicators of `i < j` and `i < k`
differ by `x` for all `i ≠ a`, then `j = k`, or `j` and `k` are `a` and `b` in some order. -/
private theorem eq_or_eq_and_eq_of_forall_ite_sub_eq (hn : n ≠ 0) {a b j k : ℕ} {x : ℤ}
    (hj : j ≤ n) (hk : k ≤ n) (ha : a ≤ n) (hb : b ≤ n)
    (hab : a = n ∧ b = 0 ∨ b = a + 1)
    (h : ∀ i ≤ n, i ≠ a → (if i < j then 1 else 0) - x = if i < k then 1 else 0) :
    k = j ∧ x = 0 ∨ j = a ∧ k = b ∧ x = (if b < a then 1 else 0) ∨
      j = b ∧ k = a ∧ x = if b < a then -1 else 0 := by
  have h₀ (i : ℕ) (hin : i ≤ n) (hi : i ≠ a) (hij : i < j ↔ i < k) : x = 0 := by
    have := h i hin hi
    simp only [hij] at this
    omega
  have h₁ (i : ℕ) (hi : i ≠ a) (hij : j ≤ i) (hik : i < k) : x = -1 := by
    have := h i (by omega) hi
    rw [ite_eq_right (by omega), ite_eq_left hik] at this
    omega
  have h₂ (i : ℕ) (hi : i ≠ a) (hij : i < j) (hik : k ≤ i) : x = 1 := by
    have := h i (by omega) hi
    rw [ite_eq_left hij, ite_eq_right (by omega)] at this
    omega
  clear h
  -- It suffices to test the indices `0`, `j`, `k`, `n` and the successor of `min j k`.
  have hite : (b < a ↔ a = n) := by omega
  obtain hjk | rfl | hjk := lt_trichotomy j k
  · have e₁ := h₁ j
    have e₂ := h₀ k
    have e₃ := h₁ (j + 1)
    have e₄ := h₀ n le_rfl
    have e₅ := h₀ 0
    clear h₀ h₁ h₂
    split_ifs <;> omega
  · obtain h | h : 0 ≠ a ∨ n ≠ a := by omega
    · exact .inl ⟨rfl, h₀ 0 (by omega) h Iff.rfl⟩
    · exact .inl ⟨rfl, h₀ n le_rfl h Iff.rfl⟩
  · have e₁ := h₂ k
    have e₂ := h₀ j
    have e₃ := h₂ (k + 1)
    have e₄ := h₀ n le_rfl
    have e₅ := h₀ 0
    clear h₀ h₁ h₂
    split_ifs <;> omega

/-- **The elements of the Iwahori–Weyl group which fix all members but one.** For `n ≠ 0`, if the
lift of `w` fixes all members of the standard chain except possibly the one which the simple
reflection `s` moves, then `w` is `1` or `s`. -/
theorem eq_one_or_eq_affineSimpleReflection_of_forall_chainPosition_eq_zero (hn : n ≠ 0)
    (h : ∀ i ≠ (affineSimpleRootIndex n t).1, ∀ k, chainPosition w i i k = 0) :
    w = 1 ∨ w = affineSimpleReflection n t := by
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  have hab' : ((affineSimpleRootIndex n t).1 : ℕ) = n ∧ ((affineSimpleRootIndex n t).2 : ℕ) = 0 ∨
      ((affineSimpleRootIndex n t).2 : ℕ) = (affineSimpleRootIndex n t).1 + 1 := by
    cases t <;> simp
  have hleft := toAdd_affineSimpleReflection_left t
  rw [SemidirectProduct.ext_iff, SemidirectProduct.ext_iff, affineSimpleReflection_right]
  generalize (affineSimpleRootIndex n t).1 = a, (affineSimpleRootIndex n t).2 = b at *
  have key (j : Fin (n + 1)) : w.right j = j ∧ (w.left (w.right j)).toAdd = 0 ∨
      j = a ∧ w.right j = b ∧ (w.left (w.right j)).toAdd = (if b < a then 1 else 0) ∨
      j = b ∧ w.right j = a ∧ (w.left (w.right j)).toAdd = if b < a then -1 else 0 := by
    simp only [Fin.ext_iff, Fin.lt_def]
    refine eq_or_eq_and_eq_of_forall_ite_sub_eq hn (by omega) (by omega) (by omega) (by omega) hab'
      fun i hin hi ↦ ?_
    have := h ⟨i, Nat.lt_succ_of_le hin⟩ (Fin.ne_of_val_ne hi) (w.right j)
    simpa only [chainPosition_apply, Perm.inv_def, symm_apply_apply, Fin.lt_def, sub_eq_zero]
      using this
  have hinj := w.right.injective
  obtain hwa | ⟨-, hwa, hxa⟩ | ⟨h, -⟩ := key a
  · have hj (j : Fin (n + 1)) : w.right j = j ∧ (w.left (w.right j)).toAdd = 0 := by
      obtain h | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ := key j
      · exact h
      · exact absurd (hwa.1.symm.trans h) hab
      · exact absurd (hinj (hwa.1.trans h.symm)) hab
    refine .inl ⟨funext fun j ↦ Multiplicative.toAdd.injective ?_, Equiv.ext fun j ↦ (hj j).1⟩
    simpa [(hj j).1] using (hj j).2
  · obtain ⟨-, hwb, hxb⟩ : b = b ∧ w.right b = a ∧
        (w.left (w.right b)).toAdd = if b < a then -1 else 0 :=
      ((key b).resolve_left fun h ↦ hab (hinj (hwa.trans h.1.symm))).resolve_left
        fun h ↦ hab h.1.symm
    have hj (j : Fin (n + 1)) (ha : j ≠ a) (hb : j ≠ b) :
        w.right j = j ∧ (w.left (w.right j)).toAdd = 0 :=
      (key j).resolve_right (not_or.2 ⟨fun h ↦ ha h.1, fun h ↦ hb h.1⟩)
    rw [hwa] at hxa
    rw [hwb] at hxb
    refine .inr ⟨funext fun j ↦ Multiplicative.toAdd.injective ?_, Equiv.ext fun j ↦ ?_⟩
    all_goals
      obtain rfl | ha := eq_or_ne j a
      · simp [hleft, hwa, hxb, hab]
      obtain rfl | hb := eq_or_ne j b
      · simp [hleft, hwb, hxa, ha]
      obtain ⟨hr, hl⟩ := hj j ha hb
      rw [hr] at hl
      simp [hleft, hr, hl, swap_apply_of_ne_of_ne, ha, hb]
  · exact absurd h hab

/-! ### Chains which differ in one member -/

section

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {ξ : B} {hξ : IsUnit (algebraMap B K ξ)}

/-- The lift of a simple reflection fixes all members of the standard chain but one. -/
theorem iwahoriWeylLift_affineSimpleReflection_smul_standardChain_of_ne {i : Fin (n + 1)}
    (hi : i ≠ (affineSimpleRootIndex n t).1) :
    iwahoriWeylLift hξ.unit (affineSimpleReflection n t) • standardChain hξ i =
      standardChain hξ i := by
  rw [iwahoriWeylLift_smul_standardChain, standardChain_def]
  simp only [chainPosition_affineSimpleReflection, ite_eq_right hi, zero_add]

variable {Λ Λ' : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}

/-- Two chains in the relative position of a simple reflection agree in all members but one. -/
theorem HasChainPosition.apply_eq_of_ne
    (h : HasChainPosition hξ (affineSimpleReflection n t) Λ Λ') {i : Fin (n + 1)}
    (hi : i ≠ (affineSimpleRootIndex n t).1) : Λ i = Λ' i := by
  obtain ⟨g, hg, hg'⟩ := hasChainPosition_iff.1 h
  rw [← hg, ← hg', iwahoriWeylLift_affineSimpleReflection_smul_standardChain_of_ne hi]

/-- If `ξ` is not a unit, and `Λ'` is in the relative position of a simple reflection to `Λ`, then
the member of `Λ'` which differs is not contained in the corresponding member of `Λ`. -/
theorem HasChainPosition.not_apply_le (hξ' : ¬IsUnit ξ) (hn : n ≠ 0)
    (h : HasChainPosition hξ (affineSimpleReflection n t) Λ Λ') :
    ¬Λ' (affineSimpleRootIndex n t).1 ≤ Λ (affineSimpleRootIndex n t).1 := by
  obtain ⟨g, hg, hg'⟩ := hasChainPosition_iff.1 h
  rw [← hg, ← hg', ProjectiveLattice.smul_le_smul_iff, iwahoriWeylLift_smul_standardChain,
    standardChain_def, diagonal_le_diagonal_iff hξ']
  intro h
  have := h (affineSimpleRootIndex n t).2
  simp [chainPosition_affineSimpleReflection, (affineSimpleRootIndex_fst_ne_snd hn t).symm] at this

/-- The exceptional member of a chain in the relative position of a simple reflection to the
standard chain lies between two diagonal lattices, the intersection and the sum of `L a` and
`m_s L a`. -/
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
  constructor
  · rw [← map_smul_diagonal_eq_of_monotone (hξ := hξ) (k := fun k ↦ ite _ _ _) ?_ ?_ hx,
      ProjectiveLattice.smul_le_smul_iff]
    · refine diagonal_antitone hξ fun k ↦ ?_
      dsimp only
      split_ifs <;> omega
    · intro i j hij
      dsimp only
      split_ifs <;> omega
    · intro i j
      split_ifs <;> omega
  · rw [← map_smul_diagonal_eq_of_monotone (hξ := hξ) (k := fun k ↦ ite _ _ _ - ite _ _ _) ?_ ?_ hx,
      ProjectiveLattice.smul_le_smul_iff]
    · refine diagonal_antitone hξ fun k ↦ ?_
      dsimp only
      split_ifs <;> omega
    · intro i j hij
      cases t <;> simp only [affineSimpleRootIndex_none, affineSimpleRootIndex_some, Fin.lt_def,
        Fin.ext_iff, Fin.val_last, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at * <;>
        split_ifs <;> omega
    · intro i j
      cases t <;> simp only [affineSimpleRootIndex_none, affineSimpleRootIndex_some, Fin.lt_def,
        Fin.ext_iff, Fin.val_last, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at * <;>
        split_ifs <;> omega

/-- The root subgroup of a simple affine root stabilizes the standard chain. -/
@[simp]
theorem affineSimpleTransvection_smul_standardChain (t : Option (Fin n)) (c : B)
    (i : Fin (n + 1)) :
    affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K c) • standardChain hξ i =
      standardChain hξ i := by
  rw [← map_affineSimpleTransvection]
  exact forall_map_smul_standardChain_eq_iff_mem.2
    (affineSimpleTransvection_mem_upperTriangularCongruenceSubgroup t ξ c) i

/-- The chains `g x_t(c) m_s L`, for the root subgroup `x_t` of a simple affine root and its simple
reflection `s`, are in relative position `s` to `g L`. -/
theorem hasChainPosition_smul_affineSimpleTransvection (g : GL (Fin (n + 1)) K) (t : Option (Fin n))
    (c : B) :
    HasChainPosition hξ (affineSimpleReflection n t) (fun i ↦ g • standardChain hξ i) fun i ↦
      (g * affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K c) *
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t)) • standardChain hξ i :=
  hasChainPosition_iff.2 ⟨g * affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K c),
    fun i ↦ by rw [mul_smul, affineSimpleTransvection_smul_standardChain],
    fun _ ↦ (mul_smul ..).symm⟩

/-- **The parameter of a chain in a panel.** For the root subgroup `x_t` of a simple affine root,
the chains `g x_t(c) m_s L` and `g x_t(d) m_s L` agree exactly when `c` and `d` agree modulo `ξ`. -/
theorem smul_standardChain_affineSimpleTransvection_eq_iff (hn : n ≠ 0)
    {g : GL (Fin (n + 1)) K} {c d : B} :
    ((fun i : Fin (n + 1) ↦ (g * affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K c) *
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t)) • standardChain hξ i) = fun i ↦
      (g * affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K d) *
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t)) • standardChain hξ i) ↔
      ξ ∣ d - c := by
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  rw [funext_iff, forall_smul_standardChain_eq_iff]
  have h : (g * affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K c) *
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t))⁻¹ *
      (g * affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K d) *
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t)) =
      (iwahoriWeylLift hξ.unit (affineSimpleReflection n t))⁻¹ *
         affineSimpleTransvection t (algebraMap B K ξ) (algebraMap B K (d - c)) *
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t) := by
    rw [map_sub, sub_eq_neg_add, affineSimpleTransvection_add, ← affineSimpleTransvection_inv]
    group
  rw [h, affineSimpleTransvection_of_ne_zero _ _ _ hn,
    iwahoriWeylLift_inv_mul_transvectionUnit_mul_iwahoriWeylLift]
  simp only [toAdd_affineSimpleReflection_left, affineSimpleReflection_right, swap_inv]
  rw [transvectionUnit_congr _ hab.symm (swap_apply_left _ _) (swap_apply_right _ _)]
  generalize (affineSimpleRootIndex n t).1 = a, (affineSimpleRootIndex n t).2 = b at *
  -- This matrix is a transvection at the position opposite to the affine root.
  obtain hlt | hlt := hab.lt_or_gt
  · simp only [hlt.not_gt, hlt, ite_true, ite_false, sub_self, zpow_zero, Units.val_one, one_mul,
      ← map_transvectionUnit]
    rw [Subgroup.mem_map_iff_mem (GeneralLinearGroup.map_injective
      (FaithfulSMul.algebraMap_injective B K)),
      transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff, Ideal.mem_span_singleton,
      or_iff_right hlt.not_gt]
  · have hu (x : K) : ((hξ.unit ^ (0 - 1 - (1 - 0) : ℤ) : Kˣ) : K) * (algebraMap B K ξ * x) =
        (hξ.unit⁻¹ : Kˣ) * x := by
      rw [show (0 - 1 - (1 - 0) : ℤ) = -1 + -1 by rfl, _root_.zpow_add, _root_.zpow_neg_one,
        Units.val_mul, mul_assoc, ← mul_assoc _ (algebraMap B K ξ), hξ.val_inv_mul, one_mul]
    simp only [hlt, hlt.not_gt, hab, hab.symm, ite_true, ite_false, hu]
    constructor
    · rintro ⟨y, -, hyx⟩
      have hyx := congrArg (fun x : GL (Fin (n + 1)) K ↦ x.val b a) hyx
      simp only [GeneralLinearGroup.map_apply, coe_transvectionUnit_apply_same] at hyx
      refine ⟨y b a, FaithfulSMul.algebraMap_injective B K ?_⟩
      rw [map_mul, hyx, ← mul_assoc, hξ.mul_val_inv, one_mul]
    · rintro ⟨q, hq⟩
      rw [hq, map_mul, ← mul_assoc, hξ.val_inv_mul, one_mul, ← map_transvectionUnit]
      exact Subgroup.mem_map_of_mem _
        ((transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2 (.inl hlt))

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

/-- **Recovering the parameter from a vector.** Let `s` be the simple reflection of `t`, with affine
root at `(a, b)`. If a lattice `M` contains the intersection of `L a` and `m_s L a`, and a vector of
their sum whose `b`-th coordinate is a unit modulo `ξ` in the scale of `m_s L a`, normalized to `1`,
then `M` contains the translate `x_t(d) m_s L a`, where `d` modulo `ξ` is the `a`-th coordinate of
the vector. The matrix `x_t(d)` is `TauCeti.GeneralLinear.affineSimpleTransvection`. -/
theorem transvectionUnit_mul_smul_standardChain_le (hn : n ≠ 0)
    {M : ProjectiveLattice B K (Fin (n + 1) → K)}
    (hM : diagonal (fun k ↦ if (affineSimpleRootIndex n t).1 ≤ k then 1 else 0) hξ ≤ M)
    {v : Fin (n + 1) → K} (hv : v ∈ M) (hvN : v ∈ diagonal (fun k ↦
        (if (affineSimpleRootIndex n t).1 < k then 1 else 0) -
          if k = (affineSimpleRootIndex n t).2 then 1 else 0) hξ) {y c : B}
    (hvb : v (affineSimpleRootIndex n t).2 = (hξ.unit ^
      ((if (affineSimpleRootIndex n t).1 < (affineSimpleRootIndex n t).2 then 1 else 0) - 1 : ℤ) :
        Kˣ) * algebraMap B K y)
    (hva : v (affineSimpleRootIndex n t).1 = algebraMap B K c)
    (hy : ξ ∣ 1 - y) {d : B} (hd : ξ ∣ d - c) :
    (transvectionUnit (affineSimpleRootIndex_fst_ne_snd hn t)
        (if (affineSimpleRootIndex n t).1 < (affineSimpleRootIndex n t).2 then algebraMap B K d
          else algebraMap B K ξ * algebraMap B K d) *
        iwahoriWeylLift hξ.unit (affineSimpleReflection n t)) •
          standardChain hξ (affineSimpleRootIndex n t).1 ≤ M := by
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  obtain ⟨q, hq⟩ := hy
  obtain ⟨r, hr⟩ := hd
  intro x hx
  -- Write `x = x_t(d) x'` with `x'` in the diagonal lattice `m_s L_a`.
  rw [mul_smul, ← SetLike.mem_coe, coe_GL_smul] at hx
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
    · simp [hkb, hab, hab.symm]
      ring
    · simp [hkb, hab, hab.symm]
      linear_combination (algebraMap B K (w b) *
        (algebraMap B K c + algebraMap B K ξ * algebraMap B K r)) * hu
  rw [Function.update_of_ne hka]
  obtain rfl | hkb := eq_or_ne k b
  · refine ⟨w k * q, ?_⟩
    obtain rfl : y = 1 - ξ * q := by rw [← hq]; ring
    rw [hvb, hwk]
    have : a < k ↔ a ≤ k := ⟨le_of_lt, fun h ↦ h.lt_of_ne hab⟩
    by_cases hak : a ≤ k
    · simp [this, hak, hka]
      ring
    · simp [this, hak, hka]
      linear_combination (algebraMap B K (w k) * algebraMap B K q) * hu
  · refine ⟨w k - w b * v' k, ?_⟩
    have : a < k ↔ a ≤ k := ⟨le_of_lt, fun h ↦ h.lt_of_ne hka.symm⟩
    rw [hwk, hvk]
    simp [this, hka, hkb]
    ring

end

section DiscreteValuationRing

variable {R L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing L]
  [Algebra R L] [IsFractionRing R L] {ϖ : R} {hϖL : IsUnit (algebraMap R L ϖ)}
  {Φ Λ Λ' : Fin (n + 1) → ProjectiveLattice R L (Fin (n + 1) → L)}

/-- **Chains which agree in all members but one.** Over a discrete valuation ring and for `n ≠ 0`,
two translates of the standard chain which agree in all members except the one which the simple
reflection `s` moves are equal or in relative position `s`. For `n = 0` the chains have only one
member, and the hypothesis is empty. -/
theorem IsStandardChain.eq_or_hasChainPosition_affineSimpleReflection (hΛ : IsStandardChain hϖL Λ)
    (hΛ' : IsStandardChain hϖL Λ') (hϖ : Irreducible ϖ) (hn : n ≠ 0)
    (h : ∀ i ≠ (affineSimpleRootIndex n t).1, Λ i = Λ' i) :
    Λ = Λ' ∨ HasChainPosition hϖL (affineSimpleReflection n t) Λ Λ' := by
  obtain ⟨w, hw⟩ := hΛ.exists_hasChainPosition hΛ' hϖ
  obtain ⟨g, hg, hg'⟩ := hasChainPosition_iff.1 hw
  obtain rfl | rfl := eq_one_or_eq_affineSimpleReflection_of_forall_chainPosition_eq_zero
      (w := w) hn fun i hi k ↦ by
    have := h i hi
    rw [← hg, ← hg', smul_left_cancel_iff, iwahoriWeylLift_smul_standardChain, standardChain_def,
      diagonal_inj hϖ.not_isUnit] at this
    simpa using (congrFun this k).symm
  · exact .inl (hasChainPosition_one_iff.1 hw).2
  · exact .inr hw

variable [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]

/-- **The closest chain in a panel.** If the simple reflection `s` does not shorten `w` from the
right, then the member in which `s` moves a chain in relative position `w` to `Φ` is determined by
the other members. -/
theorem HasChainPosition.eq_of_forall_ne (h : HasChainPosition hϖL w Φ Λ)
    (h' : HasChainPosition hϖL w Φ Λ') (hϖ : Irreducible ϖ)
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) ≤
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (w * affineSimpleReflection n t)))
    (hΛ : ∀ i ≠ (affineSimpleRootIndex n t).1, Λ i = Λ' i) : Λ = Λ' := by
  obtain rfl | hn := eq_or_ne n 0
  · -- There are no roots, and so all lengths vanish.
    have hℓ (x) : (diagonalRootBase.{v} 0).iwahoriWeylLength x = 0 :=
      (RootPairing.Base.iwahoriWeylLength_eq_zero_iff_alcoveShift _).2 fun p ↦
        (p.property (Subsingleton.elim (α := ULift (Fin 1)) _ _)).elim
    obtain ⟨w', hw'⟩ := h.isStandardChain_right.exists_hasChainPosition h'.isStandardChain_right hϖ
    obtain rfl : w' = 1 :=
      mul_eq_left.1 ((h.mul_of_length_mul_eq hw' (by simp only [hℓ])).unique h' hϖ)
    exact (hasChainPosition_one_iff.1 hw').2
  replace hw := (iwahoriWeylLength_mul_affineSimpleReflection_eq_or.{v} hn t w).resolve_right
    (by omega)
  refine (h.isStandardChain_right.eq_or_hasChainPosition_affineSimpleReflection
    h'.isStandardChain_right hϖ hn hΛ).resolve_right fun hs ↦ ?_
  have := h.mul_of_length_mul_eq hs (iwahoriWeylLength_mul_affineSimpleReflection_of_lt (by omega))
  rw [this.unique h' hϖ] at hw
  omega

omit [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component] in
/-- **The relative positions of the chains in a panel.** Let `n ≠ 0`. If `Λ` is in relative position
`w` to `Φ`, and `Λ'` agrees with `Λ` in all members except the one which the simple reflection `s`
moves, then `Λ'` is in relative position `w` or `w s` to `Φ`. -/
theorem HasChainPosition.or_mul_affineSimpleReflection (h : HasChainPosition hϖL w Φ Λ)
    (hΛ' : IsStandardChain hϖL Λ') (hϖ : Irreducible ϖ) (hn : n ≠ 0)
    (hΛ : ∀ i ≠ (affineSimpleRootIndex n t).1, Λ i = Λ' i) :
    HasChainPosition hϖL w Φ Λ' ∨ HasChainPosition hϖL (w * affineSimpleReflection n t) Φ Λ' := by
  classical
  have hws : w * affineSimpleReflection n t * affineSimpleReflection n t = w := by
    rw [mul_assoc, affineSimpleReflection_mul_self, mul_one]
  obtain hw | hw := iwahoriWeylLength_mul_affineSimpleReflection_eq_or.{0} hn t w
  · obtain rfl | hs := h.isStandardChain_right.eq_or_hasChainPosition_affineSimpleReflection
      hΛ' hϖ hn hΛ
    · exact .inl h
    · exact .inr (h.mul_of_length_mul_eq hs
        (iwahoriWeylLength_mul_affineSimpleReflection_of_lt (by omega)))
  · -- Compare with a chain in relative position `w s` to `Φ`.
    obtain ⟨Λ₀, h₀, hs₀⟩ := (hws.symm ▸ h).exists_of_mul
    obtain rfl | hs := h₀.isStandardChain_right.eq_or_hasChainPosition_affineSimpleReflection
      hΛ' hϖ hn fun i hi ↦ (hs₀.apply_eq_of_ne hi).trans (hΛ i hi)
    · exact .inr h₀
    · have := h₀.mul_of_length_mul_eq hs
        (iwahoriWeylLength_mul_affineSimpleReflection_of_lt (by rw [hws]; omega))
      exact .inl (by rwa [hws] at this)

end DiscreteValuationRing

end TauCeti.ProjectiveLattice
