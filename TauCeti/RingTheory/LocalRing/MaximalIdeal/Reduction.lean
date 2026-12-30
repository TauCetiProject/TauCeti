/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Reduction
public import TauCeti.RingTheory.LocalRing.TangentCone

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.RingTheory.Ideal.Cotangent.Span
import TauCeti.RingTheory.ReesAlgebra.FiberCone

/-!
# Reductions of the maximal ideal and the tangent cone

Let `A` be a local algebra over a field `k`, with finitely generated maximal ideal `𝔪` and residue
field `k`. Whether an ideal `J ≤ 𝔪` is a reduction of `𝔪` depends only on the linear parts of its
elements, their classes in `𝔪 ⧸ 𝔪 ^ 2`. This file compares the common zeros of these linear parts,
which are tangent vectors, with the `k`-points of the tangent cone
(`TauCeti.IsLocalRing.tangentConePoints`).

* If `J` is a reduction, the linear parts of `J` have no common zero in the tangent cone other than
  the vertex.
* If a tangent vector `v` is not a point of the tangent cone, then every ideal `J ≤ 𝔪` containing,
  modulo `𝔪 ^ 2`, all elements whose linear part vanishes at `v` is a reduction of `𝔪`.

So `𝔪` is its own only reduction exactly when every tangent vector is a point of the tangent cone.
Over a finite field this can happen although `𝔪` needs more generators than its analytic spread.

## Main results

* `TauCeti.IsLocalRing.eq_zero_of_mem_tangentConePoints_of_isReductionOf`: the linear parts of a
  reduction of `𝔪` vanish together at no point of the tangent cone but the vertex.
* `TauCeti.IsLocalRing.isReductionOf_maximalIdeal_of_notMem_tangentConePoints`: a tangent vector
  outside the tangent cone gives reductions of `𝔪`.
* `TauCeti.IsLocalRing.tangentConePoints_eq_univ_iff`: every tangent vector is a point of the
  tangent cone if and only if `𝔪` has no reduction other than itself.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Lemma 8.1.8 and Example 8.3.2.
-/

public section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing Ideal Ideal.AssociatedGraded

/-- The linear parts of the elements of a reduction of the maximal ideal vanish together at no
point of the tangent cone other than the vertex. -/
theorem eq_zero_of_mem_tangentConePoints_of_isReductionOf {k A : Type*} [CommRing k] [CommRing A]
    [IsLocalRing A] [Algebra k A] {J : Ideal A} {v : Module.Dual k (CotangentSpace A)}
    (hv : v ∈ tangentConePoints k A) (hJ : J.IsReductionOf (maximalIdeal A))
    (h : ∀ a : maximalIdeal A, (a : A) ∈ J → v ((maximalIdeal A).toCotangent a) = 0) : v = 0 := by
  have := isReduced_of_injective _
    (algebraMap_residueField_bijective_of_mem_tangentConePoints hv).injective
  obtain ⟨χ, -, hχ⟩ := mem_tangentConePoints_iff.mp hv
  obtain ⟨hJm, n, hn⟩ := isReductionOf_def.mp hJ
  -- The point kills the classes in degree `1 + n` of the elements of `J * 𝔪 ^ n`.
  have hker (x : A) (hx : x ∈ J * maximalIdeal A ^ n) :
      ∃ hx' : x ∈ maximalIdeal A ^ (1 + n), χ (mk _ (1 + n) ⟨x, hx'⟩) = 0 := by
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have ha' : a ∈ maximalIdeal A ^ 1 := (pow_one (maximalIdeal A)).symm ▸ hJm ha
      refine ⟨mul_mem_pow_add ha' hb, ?_⟩
      have hva := hχ ((maximalIdeal A).toCotangent ⟨a, hJm ha⟩)
      rw [h _ ha, ofCotangent_toCotangent] at hva
      rw [← mk_mul_mk ⟨a, ha'⟩ ⟨b, hb⟩, map_mul, hva, zero_mul]
    | add x _ y _ ihx ihy =>
      obtain ⟨hx', hx⟩ := ihx
      obtain ⟨hy', hy⟩ := ihy
      refine ⟨add_mem hx' hy', ?_⟩
      rw [← AddMemClass.mk_add_mk _ _ _ hx' hy', map_add, map_add, hx, hy, add_zero]
  -- For `a ∈ 𝔪` this applies to `a ^ (n + 1)`.
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective w
  rw [LinearMap.zero_apply]
  refine eq_zero_of_pow_eq_zero (n := n + 1) ?_
  obtain ⟨_, ha⟩ := hker _ (hn (pow_mem_pow a.property (n + 1)))
  rw [← hχ, ofCotangent_toCotangent, ← map_pow, mk_pow,
    mk_congr (by omega : (n + 1) * 1 = 1 + n)]
  exact ha

variable {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]

/-- Let `v` be a tangent vector of a local `k`-algebra with residue field `k` and finitely generated
maximal ideal `𝔪` that is not a point of the tangent cone. An ideal `J ≤ 𝔪` that contains, modulo
`𝔪 ^ 2`, every element whose linear part vanishes at `v` is a reduction of `𝔪`. -/
theorem isReductionOf_maximalIdeal_of_notMem_tangentConePoints
    (hk : Function.Surjective (algebraMap k (ResidueField A))) (hfg : (maximalIdeal A).FG)
    {v : Module.Dual k (CotangentSpace A)} (hv : v ∉ tangentConePoints k A) {J : Ideal A}
    (hJ : J ≤ maximalIdeal A) (h : ∀ a : maximalIdeal A,
      v ((maximalIdeal A).toCotangent a) = 0 → (a : A) ∈ J ⊔ maximalIdeal A ^ 2) :
    J.IsReductionOf (maximalIdeal A) := by
  rw [mem_tangentConePoints_iff_forall_isHomogeneous (a := ((↑) : maximalIdeal A → A))
    (fun a ↦ a.property) hk (by rw [Subtype.range_coe, span_eq])] at hv
  push Not at hv
  -- Some equation `P` of the tangent cone does not vanish at `v`.
  obtain ⟨n, P, hP, hmem, hne⟩ := hv
  refine isReductionOf_of_isUnit_eval hfg (x := ((↑) : maximalIdeal A → A))
    (c := fun a ↦ algebraMap k A (v ((maximalIdeal A).toCotangent a)))
    (by rw [Subtype.range_coe, span_eq]) (hP.map (algebraMap k A)) ?_ ?_ hJ fun a b ↦ ?_
  · rwa [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← pow_succ']
  · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact (MvPolynomial.aeval_algebraMap_apply A (fun a ↦ v ((maximalIdeal A).toCotangent a)) P) ▸
      (IsUnit.mk0 _ hne).map (algebraMap k A)
  · -- The linear part of `v(b) a - v(a) b` vanishes at `v`.
    rw [← sq, ← Algebra.smul_def, ← Algebra.smul_def]
    exact h (v ((maximalIdeal A).toCotangent b) • a - v ((maximalIdeal A).toCotangent a) • b) (by
      rw [map_sub, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, map_sub, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])

/-- Let `A` be a local `k`-algebra with residue field `k` and finitely generated maximal ideal.
Every tangent vector is a point of the tangent cone if and only if the maximal ideal has no
reduction other than itself. -/
theorem tangentConePoints_eq_univ_iff
    (hk : Function.Surjective (algebraMap k (ResidueField A))) (hfg : (maximalIdeal A).FG) :
    tangentConePoints k A = Set.univ ↔
      ∀ J : Ideal A, J.IsReductionOf (maximalIdeal A) → J = maximalIdeal A := by
  refine ⟨fun h J hJ ↦ ?_, fun h ↦ Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
  · -- The linear parts of `J` span the cotangent space, since otherwise they have a common zero.
    let W : Submodule A (CotangentSpace A) :=
      Submodule.span A (Set.range fun j : J ↦ (maximalIdeal A).toCotangent ⟨j, hJ.le j.property⟩)
    have hW : W.restrictScalars k = ⊤ := by
      by_contra hW
      obtain ⟨v, hv0, hv⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hW)
      exact hv0 (eq_zero_of_mem_tangentConePoints_of_isReductionOf (h ▸ Set.mem_univ v) hJ
        fun a ha ↦ hv (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩))
    have hspan := eq_span_range_of_span_toCotangent_eq_top _ ((↑) : J → A)
      (fun j ↦ hJ.le j.property) hfg (ringJacobson_eq_maximalIdeal A).ge
      ((Submodule.restrictScalars_eq_top_iff ..).mp hW)
    rw [hspan, Subtype.range_coe, span_eq]
  · -- The elements whose linear part vanishes at `v` form an ideal.
    by_contra hv
    let W : Submodule A (CotangentSpace A) :=
      (Submodule.span (ResidueField A) (LinearMap.ker v : Set (CotangentSpace A))).restrictScalars A
    have hW (w : CotangentSpace A) : w ∈ W ↔ v w = 0 := by
      have := Submodule.restrictScalars_span k (ResidueField A) hk
        (LinearMap.ker v : Set (CotangentSpace A))
      rw [Submodule.span_eq] at this
      rw [← LinearMap.mem_ker, ← this, Submodule.restrictScalars_mem, Submodule.restrictScalars_mem]
    let J : Ideal A :=
      Submodule.map (maximalIdeal A).subtype (Submodule.comap (maximalIdeal A).toCotangent W)
    have hJ : J = maximalIdeal A := h J <|
      isReductionOf_maximalIdeal_of_notMem_tangentConePoints hk hfg hv
        (Submodule.map_subtype_le _ _) fun a ha ↦ mem_sup_left ⟨a, (hW _).mpr ha, rfl⟩
    refine hv ((LinearMap.ext fun w ↦ ?_ : v = 0) ▸ zero_mem_tangentConePoints hk)
    obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective w
    obtain ⟨b, hb, hba⟩ := hJ.ge a.property
    exact Subtype.ext hba ▸ (hW _).mp hb

end TauCeti.IsLocalRing
