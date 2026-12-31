/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.SimpleReflection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection

/-!
# Lattice chains in the relative position of a simple reflection

Let `B` be a ring with an element `ξ` that becomes invertible in a `B`-algebra `K`, and let `L` be
the standard chain of lattices in `Kⁿ`. Two chains `Λ` and `Λ'` are in relative position `w`, for
`w` in the Iwahori–Weyl group `ℤⁿ ⋊ S_n`, if they are the translates of `L` and `m_w L` by the same
element of `GL_n(K)` (`TauCeti.ProjectiveLattice.HasChainPosition`). This file studies the relative
position `s`, for the transposition `s` of two adjacent indices.

The chains in relative position `s` to `g L` are the chains `g (1 + c E_ab) s L` for `c ∈ B`. Such a
chain only depends on `c` modulo `ξ`. If `ξ` generates a maximal ideal of `B`, they form an affine
line over the field `B / (ξ)`. This is the panel of type `s` through `g L`, a
projective line, without `g L`.

The relative positions of a chain `Φ` and the members of a panel are governed by the length `ℓ` of
the Iwahori–Weyl group. Let `Φ` and `Λ` be in relative position `w`, and `Λ` and `Λ'` in relative
position `s`. If `ℓ(w s) > ℓ(w)`, then `Φ` and `Λ'` are in relative position `w s`. In general, if
`ξ` generates a maximal ideal of `B`, they are in relative position `w` or `w s`. If
`ℓ(w s) < ℓ(w)` and `B` is a discrete valuation ring with fraction field `K`, the second case holds
for exactly one `Λ'`.

## Main results

* `TauCeti.ProjectiveLattice.hasChainPosition_swap_smul_standardChain_iff` and
  `TauCeti.ProjectiveLattice.smul_standardChain_swap_eq_iff`: the chains in relative position `s` to
  `g L`, and when two of them are equal.
* `TauCeti.ProjectiveLattice.HasChainPosition.eq_or_swap`: two chains in relative position `s` to
  the same chain are equal or in relative position `s`.
* `TauCeti.ProjectiveLattice.HasChainPosition.mul_swap_of_lt`,
  `TauCeti.ProjectiveLattice.HasChainPosition.or_mul_swap` and
  `TauCeti.ProjectiveLattice.HasChainPosition.existsUnique_mul_swap`: the relative positions of `Φ`
  and the chains in relative position `s` to `Λ`.
* `TauCeti.ProjectiveLattice.HasChainPosition.swap_mul_of_lt`,
  `TauCeti.ProjectiveLattice.HasChainPosition.or_swap_mul` and
  `TauCeti.ProjectiveLattice.HasChainPosition.existsUnique_swap_mul`: the versions for a simple
  reflection on the left.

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
  rw [smul_standardChain_swap_eq_iff hab.lt, hasChainPosition_smul_standardChain_iff,
    inv_mul_eq_map, iwahoriWeylLift_inr, ← map_permutationGL (algebraMap B K)]
  refine or_iff_not_imp_left.2 fun hc ↦ map_mem_doubleCoset _
    (fun _ ↦ Subgroup.mem_map_of_mem _) (fun _ ↦ Subgroup.mem_map_of_mem _) <|
    permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap_mem_doubleCoset hab.lt ?_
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
  obtain ⟨g, hg, hg'⟩ := hasChainPosition_iff.1 h
  obtain ⟨x, hx, hx'⟩ := hasChainPosition_iff.1 h'
  simp only [iwahoriWeylLift_inr, ← mul_smul] at hg' hx'
  obtain rfl := funext hg
  obtain rfl := funext hx'
  rw [hasChainPosition_smul_standardChain_iff]
  simp only [← hg', forall_smul_standardChain_eq_iff] at hx
  have := iwahoriWeylLift_mul_mul_permutationGL_swap_mem_doubleCoset_of_lt (u := hξ.unit)
    (Ideal.mem_span_singleton_self ξ) hξ.unit_spec hw (inv_mem hx)
  convert this using 1
  group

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
  obtain hw | hw :=
    iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_mul_swap_eq_or.{0} k w
  · exact .inr (h.mul_swap_of_lt h' (by omega))
  -- If multiplication by `s` shortens `w`, compare with a chain in relative position `w s` to `Φ`.
  obtain ⟨Λ₀, hΛ₀, hs₀⟩ := (hws.symm ▸ h).exists_of_mul
  rw [hasChainPosition_swap_comm] at hs₀
  obtain rfl | h₀ := hs₀.eq_or_swap hmax (Fin.castSucc_covBy_succ _) h'
  · exact .inr hΛ₀
  · have := hΛ₀.mul_swap_of_lt h₀ (by rw [hws]; omega)
    exact .inl (by rwa [hws] at this)

/-- **The chain closest to `Φ`.** Over a discrete valuation ring, if `Φ` and `Λ` are in relative
position `w`, and `ℓ(w s) < ℓ(w)` for the transposition `s` of two adjacent indices, then exactly
one chain in relative position `s` to `Λ` is in relative position `w s` to `Φ`. -/
theorem HasChainPosition.existsUnique_mul_swap [IsDomain B] [IsDiscreteValuationRing B]
    [IsFractionRing B K] (hξB : Irreducible ξ)
    {Φ Λ : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ w Φ Λ)
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (w * s)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w)) :
    ∃! Λ', HasChainPosition hξ s Λ Λ' ∧ HasChainPosition hξ (w * s) Φ Λ' := by
  have hs : s * s = 1 := by rw [← map_mul, Equiv.swap_mul_self, map_one]
  have hws : w * s * s = w := by rw [mul_assoc, hs, mul_one]
  obtain ⟨Λ₀, hΛ₀, hs₀⟩ := (hws.symm ▸ h).exists_of_mul
  rw [hasChainPosition_swap_comm] at hs₀
  refine ⟨Λ₀, ⟨hs₀, hΛ₀⟩, fun Λ' h' ↦ ?_⟩
  refine (hs₀.eq_or_swap (PrincipalIdealRing.isMaximal_of_irreducible hξB)
    (Fin.castSucc_covBy_succ _) h'.1).elim Eq.symm fun h₀ ↦ ?_
  have := (hΛ₀.mul_swap_of_lt h₀ (by rwa [hws])).unique h'.2 hξB
  rw [← this, hws] at hw
  exact absurd hw (lt_irrefl _)

/-- **Relative positions compose if the length grows**, for a simple reflection on the left: if `Λ`
and `Λ'` are in relative position `s`, `Λ'` and `Φ` are in relative position `w`, and
`ℓ(s w) > ℓ(w)`, then `Λ` and `Φ` are in relative position `s w`. -/
theorem HasChainPosition.swap_mul_of_lt
    {Φ Λ Λ' : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ s Λ Λ') (h' : HasChainPosition hξ w Λ' Φ)
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (s * w))) :
    HasChainPosition hξ (s * w) Λ Φ := by
  have hsw : w⁻¹ * s = (s * w)⁻¹ := by rw [_root_.mul_inv_rev, ← map_inv, swap_inv]
  rw [← hasChainPosition_inv_iff, ← hsw]
  exact (hasChainPosition_inv_iff.2 h').mul_swap_of_lt (hasChainPosition_swap_comm.1 h)
    (by simpa only [hsw, map_inv, RootPairing.Base.iwahoriWeylLength_inv] using hw)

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

/-- **The chain closest to `Φ`**, for a simple reflection on the left: over a discrete valuation
ring, if `Λ` and `Φ` are in relative position `w`, and `ℓ(s w) < ℓ(w)` for the transposition `s` of
two adjacent indices, then for exactly one chain `Λ'` in relative position `s` to `Λ`, `Λ'` and `Φ`
are in relative position `s w`. -/
theorem HasChainPosition.existsUnique_swap_mul [IsDomain B] [IsDiscreteValuationRing B]
    [IsFractionRing B K] (hξB : Irreducible ξ)
    {Φ Λ : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ w Λ Φ)
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (s * w)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w)) :
    ∃! Λ', HasChainPosition hξ s Λ Λ' ∧ HasChainPosition hξ (s * w) Λ' Φ := by
  have hsw : w⁻¹ * s = (s * w)⁻¹ := by rw [_root_.mul_inv_rev, ← map_inv, swap_inv]
  simpa only [hsw, hasChainPosition_inv_iff] using
    (hasChainPosition_inv_iff.2 h).existsUnique_mul_swap (k := k) hξB
      (by simpa only [hsw, map_inv, RootPairing.Base.iwahoriWeylLength_inv] using hw)

end Length

end TauCeti.ProjectiveLattice
