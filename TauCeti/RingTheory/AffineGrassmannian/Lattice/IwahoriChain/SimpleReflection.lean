/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.SimpleReflection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection

/-!
# Lattice chains in the relative position of a simple reflection

Let `B` be a commutative ring, `K` a `B`-algebra with `B → K` injective, `ξ ∈ B` an element that
becomes a unit in `K`, and `L` the standard chain of lattices in `Kⁿ`. Two chains `Λ` and `Λ'` are
in relative position `w`, for `w` in the Iwahori–Weyl group `ℤⁿ ⋊ S_n`, if they are the translates
of `L` and `m_w L` by the same element of `GL_n(K)`
(`TauCeti.ProjectiveLattice.HasChainPosition`). This file studies the relative position `s`, for the
transposition `s` of two adjacent indices.

The chains in relative position `s` to `g L` are the chains `g (1 + c E_ab) s L` for `c ∈ B`. Such a
chain only depends on `c` modulo `ξ`. If `ξ` generates a maximal ideal of `B`, they form an affine
line over the field `B / (ξ)`. This is the panel of type `s` through `g L`, a
projective line, without `g L`.

The relative positions of a chain `Φ` and the members of a panel are governed by the length `ℓ` of
the Iwahori–Weyl group. Let `Φ` and `Λ` be in relative position `w`, and `Λ` and `Λ'` in relative
position `s`. If `ℓ(w s) > ℓ(w)`, then `Φ` and `Λ'` are in relative position `w s`. In general, if
`ξ` generates a maximal ideal of `B`, they are in relative position `w` or `w s`. If
`ℓ(w s) < ℓ(w)`, the second case holds for exactly one `Λ'`.

## Main results

* `TauCeti.ProjectiveLattice.hasChainPosition_swap_smul_standardChain_iff` and
  `TauCeti.ProjectiveLattice.smul_standardChain_swap_eq_iff`: the chains in relative position `s` to
  `g L`, and when two of them are equal.
* `TauCeti.ProjectiveLattice.hasChainPosition_swap_smul_standardChain_of_isUnit`: when two of them
  are in relative position `s`.
* `TauCeti.ProjectiveLattice.smul_standardChain_swap_eq_of_mul_eq_one`: for `x y = 1` and `a < b`,
  the chain `g (1 + x E_ab) s L` is `g (1 + y E_ba) L`.
* `TauCeti.ProjectiveLattice.HasChainPosition.eq_or_swap`: two chains in relative position `s` to
  the same chain are equal or in relative position `s`.
* `TauCeti.ProjectiveLattice.HasChainPosition.mul_swap_of_lt`,
  `TauCeti.ProjectiveLattice.HasChainPosition.or_mul_swap` and
  `TauCeti.ProjectiveLattice.HasChainPosition.existsUnique_mul_swap`: the relative positions of `Φ`
  and the chains in relative position `s` to `Λ`.
* `TauCeti.ProjectiveLattice.HasChainPosition.exists_swap_right_of_gt`: if `ℓ(w s) < ℓ(w)`, there
  is a chain in the relative positions `w` and `s` between two chains in relative position `w`.
* `TauCeti.ProjectiveLattice.HasChainPosition.or_swap_mul` and
  `TauCeti.ProjectiveLattice.HasChainPosition.exists_swap_left_of_gt`: the versions of
  `TauCeti.ProjectiveLattice.HasChainPosition.or_mul_swap` and
  `TauCeti.ProjectiveLattice.HasChainPosition.exists_swap_right_of_gt` for a simple reflection on
  the left.
* `TauCeti.ProjectiveLattice.exists_iwahoriWeylBruhatLE_swap_mul_iff`: the pairs of chains in a
  relative position at most `s x` in the Bruhat order, if `s` lengthens `x`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), 5–48, §2.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.5.
-/

public section

open DoubleCoset Equiv _root_.Matrix SemidirectProduct TauCeti.GeneralLinear

namespace TauCeti.ProjectiveLattice

universe v

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {ξ : B} {hξ : IsUnit (algebraMap B K ξ)}

/-- The relative position `s` is symmetric, for the transposition `s` of two indices. -/
theorem hasChainPosition_swap_comm {a b : ι} {Λ Λ' : ι → ProjectiveLattice B K (ι → K)} :
    HasChainPosition hξ (inr (swap a b)) Λ Λ' ↔ HasChainPosition hξ (inr (swap a b)) Λ' Λ := by
  rw [← hasChainPosition_inv_iff, ← map_inv, swap_inv]

omit [FaithfulSMul B K] in
/-- The quotient of the matrices `g (1 + c E_ab) s` and `g (1 + c' E_ab) s`, for the transposition
`s` of `a` and `b`. -/
private theorem inv_mul_eq_map {a b : ι} (hab : a ≠ b) (g : GL ι K) (c c' : B) :
    (g * transvectionUnit hab (algebraMap B K c) * permutationGL (swap a b))⁻¹ *
        (g * transvectionUnit hab (algebraMap B K c') * permutationGL (swap a b)) =
      GeneralLinearGroup.map (algebraMap B K) (permutationGL (swap a b) *
        transvectionUnit hab (c' - c) * permutationGL (swap a b)) := by
  rw [sub_eq_neg_add, transvectionUnit_add, ← transvectionUnit_inv]
  simp only [_root_.mul_inv_rev, permutationGL_swap_inv, map_mul, map_inv, map_permutationGL,
    map_transvectionUnit, mul_assoc, inv_mul_cancel_left]

/-- The chains `g (1 + c E_ab) s L` and `g (1 + c' E_ab) s L` are equal exactly when `ξ` divides
`c' - c`, for the transposition `s` of two indices `a < b`. -/
theorem smul_standardChain_swap_eq_iff {a b : ι} (hab : a < b) {g : GL ι K} {c c' : B} :
    ((fun i : ι ↦ (g * transvectionUnit hab.ne (algebraMap B K c) *
        permutationGL (swap a b)) • standardChain hξ i) = fun i ↦
      (g * transvectionUnit hab.ne (algebraMap B K c') *
        permutationGL (swap a b)) • standardChain hξ i) ↔ ξ ∣ c' - c := by
  -- The quotient of the two matrices is the image of the transvection `1 + (c' - c) E_ba`.
  have h := inv_mul_eq_map (K := K) hab.ne g c c'
  rw [permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap, inv_mul_eq_iff_eq_mul] at h
  simp only [funext_iff, h, mul_smul _ (GeneralLinearGroup.map _ _), smul_left_cancel_iff,
    eq_comm (a := standardChain hξ _), forall_map_smul_standardChain_eq_iff]
  refine ⟨fun h ↦ by simpa using h b a hab, fun h k l hlk ↦ ?_⟩
  rw [coe_transvectionUnit_apply_of_ne _ hlk.ne']
  split_ifs
  exacts [h, dvd_zero ξ]

/-- If `x y = 1`, then the chains `g (1 + x E_ab) s L` and `g (1 + y E_ba) L` are equal, for the
transposition `s` of two indices `a < b`. -/
theorem smul_standardChain_swap_eq_of_mul_eq_one {a b : ι} (hab : a < b) (g : GL ι K) {x y : B}
    (h : x * y = 1) (i : ι) :
    (g * transvectionUnit hab.ne (algebraMap B K x) * permutationGL (swap a b)) •
        standardChain hξ i =
      (g * transvectionUnit hab.ne' (algebraMap B K y)) • standardChain hξ i := by
  -- By the rank one Bruhat factorization, the matrices differ by an upper triangular matrix.
  have hu : transvectionUnit hab.ne' (-y) * transvectionUnit hab.ne x *
      permutationGL (swap a b) ∈ upperTriangularGroup ι B := by
    obtain ⟨u, rfl⟩ : IsUnit x := .of_mul_eq_one y h
    obtain rfl : y = ↑u⁻¹ := (Units.inv_eq_of_mul_eq_one_right h).symm
    simpa only [inv_neg, inv_inv, Units.val_neg, neg_neg] using
      transvectionUnit_mul_transvectionUnit_mul_permutationGL_mem hab (-u⁻¹)
  have hg : g * transvectionUnit hab.ne (algebraMap B K x) * permutationGL (swap a b) =
      g * transvectionUnit hab.ne' (algebraMap B K y) * GeneralLinearGroup.map (algebraMap B K)
        (transvectionUnit hab.ne' (-y) * transvectionUnit hab.ne x *
          permutationGL (swap a b)) := by
    simp only [map_mul, map_transvectionUnit, map_permutationGL, ← transvectionUnit_inv, map_inv,
      mul_assoc, mul_inv_cancel_left]
  rw [hg, mul_smul, forall_map_smul_standardChain_eq_iff.2 fun k l hkl ↦ ?_]
  rw [UpperTriangularGroup.mem_iff.1 hu hkl]
  exact dvd_zero ξ

/-- **The chains in relative position `s` to `g L`**, for the transposition `s` of two adjacent
indices `a ⋖ b`, are the chains `g (1 + c E_ab) s L` for `c ∈ B`. -/
theorem hasChainPosition_swap_smul_standardChain_iff {a b : ι} (hab : a ⋖ b) {g : GL ι K}
    {Λ : ι → ProjectiveLattice B K (ι → K)} :
    HasChainPosition hξ (inr (swap a b)) (fun i ↦ g • standardChain hξ i) Λ ↔
      ∃ c : B, Λ = fun i ↦ (g * transvectionUnit hab.ne (algebraMap B K c) *
        permutationGL (swap a b)) • standardChain hξ i := by
  rw [hasChainPosition_iff]
  constructor
  · rintro ⟨h, hg, hΛ⟩
    obtain ⟨y, hy, hgy⟩ := forall_smul_standardChain_eq_iff.1 hg
    -- Move the factor of `y` which `s` conjugates into the stabilizer of the chain to the right.
    obtain ⟨z, -, hz, c, rfl⟩ :=
      exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup_of_covBy hab hy
    have hh : h * permutationGL (swap a b) = g * transvectionUnit hab.ne (algebraMap B K (-c)) *
        permutationGL (swap a b) * GeneralLinearGroup.map (algebraMap B K)
          (permutationGL (swap a b) * z * permutationGL (swap a b))⁻¹ := by
      rw [eq_inv_mul_iff_mul_eq] at hgy
      rw [← hgy, map_neg, ← transvectionUnit_inv, ← map_transvectionUnit]
      simp only [map_mul, map_inv, _root_.mul_inv_rev, map_permutationGL, permutationGL_swap_inv,
        mul_assoc, mul_inv_cancel_left]
      rw [← mul_assoc (permutationGL _) (permutationGL _), permutationGL_swap_mul_self, one_mul,
        mul_inv_cancel_left]
    refine ⟨-c, funext fun i ↦ ?_⟩
    rw [← hΛ, iwahoriWeylLift_inr, ← mul_smul, hh, mul_smul,
      forall_map_smul_standardChain_eq_iff_mem.2 (inv_mem hz)]
  · rintro ⟨c, rfl⟩
    refine ⟨g * transvectionUnit hab.ne (algebraMap B K c), fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [mul_smul, ← map_transvectionUnit,
        forall_map_smul_standardChain_eq_iff_mem.2
          ((transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2 (.inl hab.lt))]
    · rw [iwahoriWeylLift_inr, ← mul_smul]

/-- The chains `g (1 + c E_ab) s L` and `g (1 + c' E_ab) s L` are in relative position `s`, for the
transposition `s` of two indices `a < b`, if `c' - c` is a unit modulo `ξ`. -/
theorem hasChainPosition_swap_smul_standardChain_of_isUnit {a b : ι} (hab : a < b) {g : GL ι K}
    {c c' : B} (hc : IsUnit (Ideal.Quotient.mk (Ideal.span {ξ}) (c' - c))) :
    HasChainPosition hξ (inr (swap a b))
      (fun i ↦ (g * transvectionUnit hab.ne (algebraMap B K c) *
        permutationGL (swap a b)) • standardChain hξ i)
      fun i ↦ (g * transvectionUnit hab.ne (algebraMap B K c') *
        permutationGL (swap a b)) • standardChain hξ i := by
  rw [hasChainPosition_smul_standardChain_iff, inv_mul_eq_map, iwahoriWeylLift_inr,
    ← map_permutationGL (algebraMap B K)]
  exact map_mem_doubleCoset _ (fun _ ↦ Subgroup.mem_map_of_mem _)
    (fun _ ↦ Subgroup.mem_map_of_mem _) <|
    permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap_mem_doubleCoset hab hc

/-- Two chains `Λ'` and `Λ''` in relative position `s` to the same chain, for the transposition `s`
of two adjacent indices, are equal or in relative position `s`, if `ξ` generates a maximal ideal. -/
theorem HasChainPosition.eq_or_swap (hmax : (Ideal.span {ξ}).IsMaximal)
    {a b : ι} (hab : a ⋖ b)
    {Λ Λ' Λ'' : ι → ProjectiveLattice B K (ι → K)}
    (h : HasChainPosition hξ (inr (swap a b)) Λ Λ')
    (h' : HasChainPosition hξ (inr (swap a b)) Λ Λ'') :
    Λ' = Λ'' ∨ HasChainPosition hξ (inr (swap a b)) Λ' Λ'' := by
  obtain ⟨g, hg⟩ := isStandardChain_iff.1 h.isStandardChain_left
  obtain rfl := funext hg
  obtain ⟨c, rfl⟩ := (hasChainPosition_swap_smul_standardChain_iff hab).1 h
  obtain ⟨c', rfl⟩ := (hasChainPosition_swap_smul_standardChain_iff hab).1 h'
  rw [smul_standardChain_swap_eq_iff hab.lt]
  refine or_iff_not_imp_left.2 fun hc ↦ hasChainPosition_swap_smul_standardChain_of_isUnit hab.lt ?_
  let := Ideal.Quotient.field (Ideal.span {ξ})
  rwa [isUnit_iff_ne_zero, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-! ### Relative positions and lengths -/

section Length

variable {n : ℕ} [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))} {k : Fin n}

/-- The transposition of the indices `k` and `k + 1`, in the Iwahori–Weyl group. -/
local notation "s" => (inr (swap k.castSucc k.succ) :
  PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))

/-- **Relative positions compose if the length grows.** If `Φ` and `Λ` are in relative position `w`,
`Λ` and `Λ'` are in relative position `s`, for the transposition `s` of two adjacent indices, and
`ℓ(w s) > ℓ(w)`, then `Φ` and `Λ'` are in relative position `w s`. -/
theorem HasChainPosition.mul_swap_of_lt
    {Φ Λ Λ' : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ w Φ Λ) (h' : HasChainPosition hξ s Λ Λ')
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (w * s))) :
    HasChainPosition hξ (w * s) Φ Λ' := by
  have hlen := iwahoriWeylLength_mul_affineSimpleReflection_of_lt.{v} (t := some k) (w := w)
    (by rwa [affineSimpleReflection_some])
  rw [affineSimpleReflection_some] at hlen
  exact h.mul_of_length_mul_eq h' hlen

omit [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component] in
/-- If `Φ` and `Λ` are in relative position `w`, and `ξ` generates a maximal ideal, then `Φ` is in
relative position `w` or `w s` to every chain in relative position `s` to `Λ`, for the transposition
`s` of two adjacent indices. -/
theorem HasChainPosition.or_mul_swap (hmax : (Ideal.span {ξ}).IsMaximal)
    {Φ Λ Λ' : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ w Φ Λ) (h' : HasChainPosition hξ s Λ Λ') :
    HasChainPosition hξ w Φ Λ' ∨ HasChainPosition hξ (w * s) Φ Λ' := by
  classical
  have hws : w * s * s = w := by rw [mul_assoc, ← map_mul, Equiv.swap_mul_self, map_one, mul_one]
  have hw := iwahoriWeylLength_mul_affineSimpleReflection_eq_or.{0} (Nat.ne_zero_of_lt k.isLt)
    (some k) w
  rw [affineSimpleReflection_some] at hw
  obtain hw | hw := hw
  · exact .inr (h.mul_swap_of_lt h' (by omega))
  -- If multiplication by `s` shortens `w`, compare with a chain in relative position `w s` to `Φ`.
  obtain ⟨Λ₀, hΛ₀, hs₀⟩ := (hws.symm ▸ h).exists_of_mul
  rw [hasChainPosition_swap_comm] at hs₀
  obtain rfl | h₀ := hs₀.eq_or_swap hmax (Fin.castSucc_covBy_succ _) h'
  · exact .inr hΛ₀
  · have := hΛ₀.mul_swap_of_lt h₀ (by rw [hws]; omega)
    exact .inl (by rwa [hws] at this)

/-- **The chain closest to `Φ`.** If `Φ` and `Λ` are in relative position `w`, and `ℓ(w s) < ℓ(w)`
for the transposition `s` of two adjacent indices, then exactly one chain in relative position `s`
to `Λ` is in relative position `w s` to `Φ`. -/
theorem HasChainPosition.existsUnique_mul_swap
    {Φ Λ : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ w Φ Λ)
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (w * s)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w)) :
    ∃! Λ', HasChainPosition hξ s Λ Λ' ∧ HasChainPosition hξ (w * s) Φ Λ' := by
  have hws : w * s * s = w := by rw [mul_assoc, ← map_mul, Equiv.swap_mul_self, map_one, mul_one]
  obtain ⟨g, hg, hg'⟩ := hasChainPosition_iff.1 h
  simp only [← mul_smul] at hg'
  obtain rfl := funext hg
  obtain rfl := funext hg'
  -- The chains in relative position `s` to `g m_w L` are `g m_w (1 + c E) s L`.
  have hs (Λ) := hasChainPosition_swap_smul_standardChain_iff (hξ := hξ)
    (Fin.castSucc_covBy_succ k) (g := g * iwahoriWeylLift hξ.unit w) (Λ := Λ)
  have hmul (c : B) : g⁻¹ * (g * iwahoriWeylLift hξ.unit w *
      transvectionUnit k.castSucc_lt_succ.ne (algebraMap B K c) *
        permutationGL (swap k.castSucc k.succ)) = iwahoriWeylLift hξ.unit (w * s) *
          transvectionUnit k.castSucc_lt_succ.ne' (algebraMap B K c) := by
    rw [map_mul, iwahoriWeylLift_inr,
      ← permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap k.castSucc_lt_succ.ne]
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (permutationGL _) (permutationGL _), permutationGL_swap_mul_self, one_mul]
  refine ⟨_, ⟨(hs _).2 ⟨0, rfl⟩, ?_⟩, ?_⟩
  · rw [hasChainPosition_smul_standardChain_iff, hmul, map_zero, transvectionUnit_zero, mul_one]
    exact mem_doubleCoset_self _ _ _
  · rintro Λ' ⟨h₁, h₂⟩
    obtain ⟨c, rfl⟩ := (hs _).1 h₁
    rw [hasChainPosition_smul_standardChain_iff, hmul] at h₂
    rw [smul_standardChain_swap_eq_iff k.castSucc_lt_succ, zero_sub, dvd_neg]
    exact Ideal.mem_span_singleton.1 <| mem_of_iwahoriWeylLift_mul_transvectionUnit_mem_doubleCoset
      (Ideal.mem_span_singleton_self ξ) hξ.unit_spec (by rwa [hws]) h₂

/-- **A chain between two chains.** Let `ℓ(w s) < ℓ(w)` for the transposition `s` of two adjacent
indices. If `Φ` and `Λ` are in relative position `w`, there is a chain `Λ'` such that `Φ` and `Λ'`
are in relative position `w`, and `Λ'` and `Λ` are in relative position `s`. For `Φ` and `Λ` in
relative position `w s` this is `TauCeti.ProjectiveLattice.HasChainPosition.exists_of_mul`. -/
theorem HasChainPosition.exists_swap_right_of_gt
    {Φ Λ : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ w Φ Λ)
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (w * s)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w)) :
    ∃ Λ', HasChainPosition hξ w Φ Λ' ∧ HasChainPosition hξ s Λ' Λ := by
  have hws : w * s * s = w := by rw [mul_assoc, ← map_mul, Equiv.swap_mul_self, map_one, mul_one]
  have hcov := Fin.castSucc_covBy_succ k
  obtain ⟨g, hg⟩ := isStandardChain_iff.1 h.isStandardChain_right
  obtain rfl := funext hg
  -- Choose a member of the panel through `Λ` other than `Λ` and the chain `Λ₀` closest to `Φ`.
  obtain ⟨Λ₀, hΛ₀, hs₀⟩ := (hws.symm ▸ h).exists_of_mul
  rw [hasChainPosition_swap_comm] at hs₀
  obtain ⟨c, rfl⟩ := (hasChainPosition_swap_smul_standardChain_iff hcov).1 hs₀
  have hs := hasChainPosition_swap_smul_standardChain_of_isUnit (hξ := hξ) (g := g) hcov.lt
    (c := c) (c' := c + 1) (by simp)
  exact ⟨_, by simpa only [hws] using hΛ₀.mul_swap_of_lt hs (by rwa [hws]),
    hasChainPosition_swap_comm.1 <|
      (hasChainPosition_swap_smul_standardChain_iff hcov).2 ⟨c + 1, rfl⟩⟩

omit [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component] in
/-- If `Λ` and `Φ` are in relative position `w`, and `ξ` generates a maximal ideal, then every chain
in relative position `s` to `Λ` is in relative position `w` or `s w` to `Φ`, for the transposition
`s` of two adjacent indices. This is the version of
`TauCeti.ProjectiveLattice.HasChainPosition.or_mul_swap` for a simple reflection on the left. -/
theorem HasChainPosition.or_swap_mul (hmax : (Ideal.span {ξ}).IsMaximal)
    {Φ Λ Λ' : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ s Λ Λ') (h' : HasChainPosition hξ w Λ Φ) :
    HasChainPosition hξ w Λ' Φ ∨ HasChainPosition hξ (s * w) Λ' Φ := by
  have hsw : w⁻¹ * s = (s * w)⁻¹ := by rw [_root_.mul_inv_rev, ← map_inv, swap_inv]
  simpa only [hsw, hasChainPosition_inv_iff] using
    (hasChainPosition_inv_iff.2 h').or_mul_swap hmax h

/-- **A chain between two chains**, for a simple reflection on the left. Let
`ℓ(s w) < ℓ(w)` for the transposition `s` of two adjacent indices. If `Λ` and `Φ` are in relative
position `w`, there is a chain `Λ'` such that `Λ` and `Λ'` are in relative position `s`, and `Λ'`
and `Φ` are in relative position `w`. -/
theorem HasChainPosition.exists_swap_left_of_gt
    {Φ Λ : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ w Λ Φ)
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (s * w)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w)) :
    ∃ Λ', HasChainPosition hξ s Λ Λ' ∧ HasChainPosition hξ w Λ' Φ := by
  have hsw : w⁻¹ * s = (s * w)⁻¹ := by rw [_root_.mul_inv_rev, ← map_inv, swap_inv]
  obtain ⟨Λ', h₁, h₂⟩ := (hasChainPosition_inv_iff.2 h).exists_swap_right_of_gt (k := k)
    (by simpa only [hsw, map_inv, RootPairing.Base.iwahoriWeylLength_inv] using hw)
  exact ⟨Λ', hasChainPosition_swap_comm.1 h₂, hasChainPosition_inv_iff.1 h₁⟩

/-- **One step of a gallery.** Suppose that `ξ` generates a maximal ideal, and that the
transposition `s` of two adjacent indices lengthens `x`. Then `Λ` and `Λ''` are in a relative
position at most `s x` in the Bruhat order exactly when `Λ`, or some chain in relative position `s`
to `Λ`, is in a relative position at most `x` to `Λ''`. -/
theorem exists_iwahoriWeylBruhatLE_swap_mul_iff (hmax : (Ideal.span {ξ}).IsMaximal) {k : Fin n}
    (hx : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1)
          (inr (swap k.castSucc k.succ) * x))) :
    (∃ y, (diagonalRootBase.{v} n).IwahoriWeylBruhatLE
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr (swap k.castSucc k.succ) * x)) ∧
        HasChainPosition hξ y Λ Λ'') ↔
      ∃ y, (diagonalRootBase.{v} n).IwahoriWeylBruhatLE
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) ∧
        (HasChainPosition hξ y Λ Λ'' ∨ ∃ Λ',
          HasChainPosition hξ (inr (swap k.castSucc k.succ)) Λ Λ' ∧
            HasChainPosition hξ y Λ' Λ'') := by
  have hlift (y) := iwahoriWeylBruhatLE_affineSimpleReflection_mul_iff.{v} (t := some k) (v := y)
    (by rwa [affineSimpleReflection_some])
  simp only [affineSimpleReflection_some] at hlift
  have hs (y : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
      inr (swap k.castSucc k.succ) * (inr (swap k.castSucc k.succ) * y) = y := by
    rw [← mul_assoc, ← map_mul, Equiv.swap_mul_self, map_one, one_mul]
  simp only [hlift]
  constructor
  · rintro ⟨y, hy | hy, h⟩
    · exact ⟨y, hy, .inl h⟩
    · exact ⟨_, hy, .inr ((hs y).symm ▸ h).exists_of_mul⟩
  · rintro ⟨y, hy, h | ⟨Λ', h, h'⟩⟩
    · exact ⟨y, .inl hy, h⟩
    · obtain h | h := (hasChainPosition_swap_comm.1 h).or_swap_mul hmax h'
      · exact ⟨y, .inl hy, h⟩
      · exact ⟨_, .inr (by rwa [hs]), h⟩

end Length

end TauCeti.ProjectiveLattice
