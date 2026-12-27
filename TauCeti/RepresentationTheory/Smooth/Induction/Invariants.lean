/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.DFinsupp.Basic
public import TauCeti.RepresentationTheory.Coinduced.Invariants
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Invariants of smooth and compact induction

Let `H` and `K` be subgroups of a topological group `G`, with `K` open, and `σ` a representation
of `H` on an `A`-module `V`. Choose representatives `c q` of the double cosets
`q ∈ H \ G / K`. Evaluation at the representatives identifies the `K`-invariants of smooth
induction with a product, and, for `K` compact open, those of compact induction with a direct
sum:

* `(Ind_H^G σ)^K ≃ ∏_{q ∈ H \ G / K} σ^{H ∩ c q K (c q)⁻¹}`
  (`Representation.invariantsSmoothVectorsCoindEquiv`);
* `(c-Ind_H^G σ)^K ≃ ⨁_{q ∈ H \ G / K} σ^{H ∩ c q K (c q)⁻¹}`
  (`Representation.invariantsCompactInductionEquiv`).

In particular, if `G = H K`, then `(Ind_H^G σ)^K ≃ σ^{H ∩ K}` by evaluation at `1`
(`Representation.invariantsSmoothVectorsCoindEquivOfMulEqUniv`).

The first follows from the algebraic computation of the `K`-invariants of coinduction
(`Representation.invariantsCoindEquiv`), since for `K` open every `K`-invariant function is
smooth. For the second, the support modulo `H` of a `K`-invariant function `f` is the union,
over the double cosets `q` with `f (c q) ≠ 0`, of the `K`-orbits of the cosets `(c q)⁻¹ H`
(`Representation.coindSupport_eq_biUnion`). These orbits are pairwise disjoint; they are open
when `K` is open and compact when `K` is compact. So the support is compact exactly when only
finitely many double cosets meet it (`Representation.isCompact_coindSupport_iff_finite`). Neither
statement needs `σ` to be smooth, nor `H` to be closed.

Here `Ind_H^G σ` is the smooth part of `σ.coind H.subtype`, the object of
`TauCeti.SmoothRep.indFunctor`, and `c-Ind_H^G σ` is `Representation.compactInduction`. Computing
invariants level by level is how exactness of induction is proved.

## Main definitions

* `Representation.invariantsSmoothVectorsCoindEquiv σ hK hc`: for `K` open, the isomorphism
  `(Ind_H^G σ)^K ≃ ∏_q σ^{H ∩ c q K (c q)⁻¹}`, `f ↦ (q ↦ f (c q))`.
* `Representation.invariantsSmoothVectorsCoindEquivOfMulEqUniv σ hK hHK`: for `K` open and
  `G = H K`, the isomorphism `(Ind_H^G σ)^K ≃ σ^{H ∩ K}`, `f ↦ f 1`.
* `Representation.invariantsCompactInductionEquiv σ hKo hKc hc`: for `K` compact open, the
  isomorphism `(c-Ind_H^G σ)^K ≃ ⨁_q σ^{H ∩ c q K (c q)⁻¹}`, `f ↦ (q ↦ f (c q))`.

## Main results

* `Representation.isCompact_coindSupport_iff_finite`: for `K` compact open, a `K`-invariant
  coinduced function has compact support modulo `H` if and only if it is nonzero at only
  finitely many representatives.
* `Representation.exists_finite_forall_apply_eq_of_mem_compactInduction`: up to the action of `H`,
  a vector of `c-Ind_H^G σ` takes only finitely many values.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4.
* J. Bernstein, *Second adjointness for representations of reductive p-adic groups*, 1987
  manuscript, §2.3 (vii).
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §§2.4–2.5.
-/

public section

open TauCeti Set
open scoped Pointwise

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] {H : Subgroup G} (σ : Representation A H V) {K : Subgroup G}
  {c : DoubleCoset.Quotient (H : Set G) K → G}

/-! ### Smooth induction -/

section Induction

variable (K) in
/-- **Invariants of smooth induction.** For an open subgroup `K` and representatives `c q` of the
double cosets `q ∈ H \ G / K`, evaluation at the representatives identifies the `K`-invariants of
the smooth induction `Ind_H^G σ` (the smooth vectors of `σ.coind H.subtype`) with the product over
`H \ G / K` of the vectors of `σ` fixed by `H ∩ c q K (c q)⁻¹`. -/
noncomputable def invariantsSmoothVectorsCoindEquiv (hK : IsOpen (K : Set G))
    (hc : ∀ q, DoubleCoset.mk H K (c q) = q) :
    invariants (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      ((σ.coind H.subtype).smoothVectors.toRepresentation.comp K.subtype) ≃ₗ[A]
      ∀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype) :=
  ((σ.coind H.subtype).invariantsSmoothVectorsEquiv hK).trans (σ.invariantsCoindEquiv K hc)

/-- The isomorphism `invariantsSmoothVectorsCoindEquiv` evaluates at the representative `c q`. -/
@[simp]
theorem coe_invariantsSmoothVectorsCoindEquiv_apply (hK : IsOpen (K : Set G))
    (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (f : invariants (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      ((σ.coind H.subtype).smoothVectors.toRepresentation.comp K.subtype))
    (q : DoubleCoset.Quotient (H : Set G) K) :
    (σ.invariantsSmoothVectorsCoindEquiv K hK hc f q : V) = f.val.val.val (c q) := by
  rw [invariantsSmoothVectorsCoindEquiv, LinearEquiv.trans_apply, coe_invariantsCoindEquiv_apply,
    coe_invariantsSmoothVectorsEquiv_apply]

/-- The inverse of `invariantsSmoothVectorsCoindEquiv` sends a family `w` to the function with
value `σ h (w q)` at every point `g` of the coset `h * c q * K`. -/
theorem invariantsSmoothVectorsCoindEquiv_symm_apply (hK : IsOpen (K : Set G))
    (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (w : ∀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype))
    {g : G} {h : H} {q : DoubleCoset.Quotient (H : Set G) K} (hg : ((h * c q : G) : G ⧸ K) = g) :
    ((σ.invariantsSmoothVectorsCoindEquiv K hK hc).symm w).val.val.val g = σ h (w q) := by
  rw [invariantsSmoothVectorsCoindEquiv, LinearEquiv.symm_trans_apply,
    coe_coe_invariantsSmoothVectorsEquiv_symm_apply]
  exact σ.invariantsCoindEquiv_symm_apply hc w hg

/-- The inverse of `invariantsSmoothVectorsCoindEquiv` takes the value `w q` at the representative
`c q`. -/
@[simp]
theorem invariantsSmoothVectorsCoindEquiv_symm_apply_rep (hK : IsOpen (K : Set G))
    (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (w : ∀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype))
    (q : DoubleCoset.Quotient (H : Set G) K) :
    ((σ.invariantsSmoothVectorsCoindEquiv K hK hc).symm w).val.val.val (c q) = w q := by
  rw [← σ.coe_invariantsSmoothVectorsCoindEquiv_apply hK hc, LinearEquiv.apply_symm_apply]

variable (K) in
/-- **Invariants of smooth induction when `G = H K`.** For an open subgroup `K` with `H * K` all of
`G`, so that every element of `G` is a product `h * k` (`h ∈ H`, `k ∈ K`), evaluation at `1`
identifies the `K`-invariants of the smooth induction `Ind_H^G σ` with the vectors of `σ` fixed by
`H ∩ K`. -/
noncomputable def invariantsSmoothVectorsCoindEquivOfMulEqUniv (hK : IsOpen (K : Set G))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    invariants (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      ((σ.coind H.subtype).smoothVectors.toRepresentation.comp K.subtype) ≃ₗ[A]
      invariants (σ.comp (K.subgroupOf H).subtype) :=
  ((σ.coind H.subtype).invariantsSmoothVectorsEquiv hK).trans
    (σ.invariantsCoindEquivOfMulEqUniv K hHK)

/-- The isomorphism `invariantsSmoothVectorsCoindEquivOfMulEqUniv` evaluates at `1`. -/
@[simp]
theorem coe_invariantsSmoothVectorsCoindEquivOfMulEqUniv_apply (hK : IsOpen (K : Set G))
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    (f : invariants (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      ((σ.coind H.subtype).smoothVectors.toRepresentation.comp K.subtype)) :
    (σ.invariantsSmoothVectorsCoindEquivOfMulEqUniv K hK hHK f : V) = f.val.val.val 1 := by
  rw [invariantsSmoothVectorsCoindEquivOfMulEqUniv, LinearEquiv.trans_apply,
    coe_invariantsCoindEquivOfMulEqUniv_apply, coe_invariantsSmoothVectorsEquiv_apply]

/-- The inverse of `invariantsSmoothVectorsCoindEquivOfMulEqUniv` sends a vector `w` fixed by
`H ∩ K` to the function with value `σ h w` at `h * k`. -/
theorem invariantsSmoothVectorsCoindEquivOfMulEqUniv_symm_apply_mul (hK : IsOpen (K : Set G))
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    (w : invariants (σ.comp (K.subgroupOf H).subtype)) (h : H) {k : G} (hk : k ∈ K) :
    ((σ.invariantsSmoothVectorsCoindEquivOfMulEqUniv K hK hHK).symm w).val.val.val (h * k) =
      σ h w := by
  rw [invariantsSmoothVectorsCoindEquivOfMulEqUniv, LinearEquiv.symm_trans_apply,
    coe_coe_invariantsSmoothVectorsEquiv_symm_apply]
  exact σ.invariantsCoindEquivOfMulEqUniv_symm_apply_mul hHK w h hk

/-- The inverse of `invariantsSmoothVectorsCoindEquivOfMulEqUniv` takes the value `w` at `1`. -/
@[simp]
theorem invariantsSmoothVectorsCoindEquivOfMulEqUniv_symm_apply_one (hK : IsOpen (K : Set G))
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    (w : invariants (σ.comp (K.subgroupOf H).subtype)) :
    ((σ.invariantsSmoothVectorsCoindEquivOfMulEqUniv K hK hHK).symm w).val.val.val 1 = w := by
  rw [← σ.coe_invariantsSmoothVectorsCoindEquivOfMulEqUniv_apply hK hHK,
    LinearEquiv.apply_symm_apply]

end Induction

/-! ### Support modulo `H` of `K`-invariant functions -/

section Support

/-- For `K` open, a `K`-invariant coinduced function whose support modulo `H` is compact is
nonzero at only finitely many representatives. -/
theorem finite_of_isCompact_coindSupport (hK : IsOpen (K : Set G))
    (hc : ∀ q, DoubleCoset.mk H K (c q) = q) {f : σ.coindV H.subtype}
    (hf : f ∈ invariants ((σ.coind H.subtype).comp K.subtype))
    (hcpt : IsCompact (coindSupport f)) : {q | f.val (c q) ≠ 0}.Finite := by
  let O q := (fun k : G ↦ ((k * (c q)⁻¹ : G) : G ⧸ H)) '' (K : Set G)
  -- The orbits are open, as images of the open sets `K * (c q)⁻¹` under the open quotient map.
  have hO q : IsOpen (O q) := by
    have e : O q = QuotientGroup.mk '' ((· * (c q)⁻¹) '' (K : Set G)) := (image_image _ _ _).symm
    rw [e]
    exact QuotientGroup.isOpenMap_coe _ (isOpenMap_mul_right _ _ hK)
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover O hO <| by
    rw [σ.coindSupport_eq_biUnion hc hf]
    exact iUnion₂_subset_iUnion _ _
  refine t.finite_toSet.subset fun q hq ↦ ?_
  -- The coset `(c q)⁻¹ H` lies in the support, so in the orbit of some `q' ∈ t`, and `q = q'`.
  obtain ⟨q', hq', k, hk, e⟩ := mem_iUnion₂.1 (ht (coindSupport_mk_inv_mem_iff.2 hq))
  have hqq' := doubleCosetMk_eq_of_mk_inv_eq_mk_mul_inv hk e.symm
  rw [hc, hc] at hqq'
  exact hqq' ▸ hq'

/-- For `K` compact, a `K`-invariant coinduced function nonzero at only finitely many
representatives has compact support modulo `H`. -/
theorem isCompact_coindSupport_of_finite (hK : IsCompact (K : Set G))
    (hc : ∀ q, DoubleCoset.mk H K (c q) = q) {f : σ.coindV H.subtype}
    (hf : f ∈ invariants ((σ.coind H.subtype).comp K.subtype))
    (hfin : {q | f.val (c q) ≠ 0}.Finite) : IsCompact (coindSupport f) := by
  rw [σ.coindSupport_eq_biUnion hc hf]
  exact hfin.isCompact_biUnion fun q _ ↦
    hK.image (QuotientGroup.continuous_mk.comp (continuous_mul_const _))

/-- **Compact support of `K`-invariant coinduced functions.** For `K` compact open, a
`K`-invariant coinduced function has compact support modulo `H` if and only if it is nonzero at
only finitely many representatives of the double cosets `H \ G / K`. -/
theorem isCompact_coindSupport_iff_finite (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (hc : ∀ q, DoubleCoset.mk H K (c q) = q) {f : σ.coindV H.subtype}
    (hf : f ∈ invariants ((σ.coind H.subtype).comp K.subtype)) :
    IsCompact (coindSupport f) ↔ {q | f.val (c q) ≠ 0}.Finite :=
  ⟨σ.finite_of_isCompact_coindSupport hKo hc hf, σ.isCompact_coindSupport_of_finite hKc hc hf⟩

end Support

/-! ### Compact induction -/

section CompactInduction

variable (K) in
/-- **Invariants of compact induction.** For a compact open subgroup `K` and representatives
`c q` of the double cosets `q ∈ H \ G / K`, evaluation at the representatives identifies the
`K`-invariants of the compact induction `c-Ind_H^G σ` with the direct sum over `H \ G / K` of the
vectors of `σ` fixed by `H ∩ c q K (c q)⁻¹`. -/
noncomputable def invariantsCompactInductionEquiv (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (hc : ∀ q, DoubleCoset.mk H K (c q) = q) :
    invariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp K.subtype) ≃ₗ[A]
      Π₀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype) where
  toFun f := DFinsupp.ofSupportFinite (σ.invariantsCoindEquiv K hc
      (σ.compactInduction.invariantsToRepresentationCompToInvariants K.subtype f)) <| by
    refine (σ.finite_of_isCompact_coindSupport hKo hc
      (σ.compactInduction.invariantsToRepresentationCompToInvariants K.subtype f).property
      ?_).subset fun q hq h0 ↦ hq ?_
    · rw [Subrepresentation.coe_invariantsToRepresentationCompToInvariants_apply]
      exact (mem_compactInduction_iff.1 f.val.property).2
    exact Subtype.ext ((σ.coe_invariantsCoindEquiv_apply hc _ q).trans h0)
  map_add' f f' := DFinsupp.ext fun q ↦ by simp
  map_smul' r f := DFinsupp.ext fun q ↦ by simp
  invFun w :=
    let f := (σ.invariantsCoindEquiv K hc).symm w
    have hfin : {q | f.val.val (c q) ≠ 0}.Finite :=
      w.finite_support.subset fun q hq h0 ↦ hq (by simp [f, h0])
    ⟨⟨f.val, mem_compactInduction_iff.2 ⟨invariants_le_toSubmodule_smoothVectors hKo f.property,
      σ.isCompact_coindSupport_of_finite hKc hc f.property hfin⟩⟩,
      Subrepresentation.mem_invariants_toRepresentation_comp_iff.2 f.property⟩
  left_inv f := Subtype.ext <| Subtype.ext <| by
    dsimp only
    rw [DFinsupp.ofSupportFinite_coe, LinearEquiv.symm_apply_apply,
      Subrepresentation.coe_invariantsToRepresentationCompToInvariants_apply]
  right_inv w := DFinsupp.ext fun q ↦ by
    dsimp only
    rw [DFinsupp.ofSupportFinite_apply]
    refine (congrArg (fun f ↦ σ.invariantsCoindEquiv K hc f q) (Subtype.ext ?_)).trans
      (congrFun ((σ.invariantsCoindEquiv K hc).apply_symm_apply w) q)
    exact Subrepresentation.coe_invariantsToRepresentationCompToInvariants_apply _ _ _

/-- The isomorphism `invariantsCompactInductionEquiv` evaluates at the representative `c q`. -/
@[simp]
theorem coe_invariantsCompactInductionEquiv_apply (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (f : invariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp K.subtype))
    (q : DoubleCoset.Quotient (H : Set G) K) :
    (σ.invariantsCompactInductionEquiv K hKo hKc hc f q : V) = f.val.val.val (c q) := by
  rw [← Subrepresentation.coe_invariantsToRepresentationCompToInvariants_apply,
    ← σ.coe_invariantsCoindEquiv_apply hc]
  exact congrArg Subtype.val (DFinsupp.ofSupportFinite_apply _ _ q)

/-- As a `K`-invariant coinduced function, the inverse of `invariantsCompactInductionEquiv` at `w`
is the inverse of `invariantsCoindEquiv` at the family `w`. -/
private theorem inclusion_invariantsCompactInductionEquiv_symm_apply
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (w : Π₀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype)) :
    σ.compactInduction.invariantsToRepresentationCompToInvariants K.subtype
        ((σ.invariantsCompactInductionEquiv K hKo hKc hc).symm w) =
      (σ.invariantsCoindEquiv K hc).symm w := by
  refine (LinearEquiv.eq_symm_apply _).2 (funext fun q ↦ Subtype.ext ?_)
  rw [coe_invariantsCoindEquiv_apply,
    Subrepresentation.coe_invariantsToRepresentationCompToInvariants_apply,
    ← σ.coe_invariantsCompactInductionEquiv_apply hKo hKc hc, LinearEquiv.apply_symm_apply]

/-- The inverse of `invariantsCompactInductionEquiv` sends a finitely supported family `w` to the
function with value `σ h (w q)` at every point `g` of the coset `h * c q * K`. -/
theorem invariantsCompactInductionEquiv_symm_apply (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (w : Π₀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype))
    {g : G} {h : H} {q : DoubleCoset.Quotient (H : Set G) K} (hg : ((h * c q : G) : G ⧸ K) = g) :
    ((σ.invariantsCompactInductionEquiv K hKo hKc hc).symm w).val.val.val g = σ h (w q) := by
  rw [← Subrepresentation.coe_invariantsToRepresentationCompToInvariants_apply,
    σ.inclusion_invariantsCompactInductionEquiv_symm_apply]
  exact σ.invariantsCoindEquiv_symm_apply hc w hg

/-- The inverse of `invariantsCompactInductionEquiv` takes the value `w q` at the representative
`c q`. -/
@[simp]
theorem invariantsCompactInductionEquiv_symm_apply_rep (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (w : Π₀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype))
    (q : DoubleCoset.Quotient (H : Set G) K) :
    ((σ.invariantsCompactInductionEquiv K hKo hKc hc).symm w).val.val.val (c q) = w q := by
  rw [← σ.coe_invariantsCompactInductionEquiv_apply hKo hKc hc, LinearEquiv.apply_symm_apply]

end CompactInduction

section FiniteValues

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid V] [Module A V] {H : Subgroup G} (σ : Representation A H V)

/-- A vector of the compact induction takes, up to the action of `H`, only finitely many values:
there is a finite set `s` of vectors such that every value of `f` is `σ h v` with `h : H` and
`v ∈ s`. -/
theorem exists_finite_forall_apply_eq_of_mem_compactInduction {f : σ.coindV H.subtype}
    (hf : f ∈ σ.compactInduction) :
    ∃ s : Set V, s.Finite ∧ ∀ x : G, ∃ h : H, ∃ v ∈ s, f.val x = σ h v := by
  obtain ⟨hs, hc⟩ := mem_compactInduction_iff.1 hf
  let r (x : G) := f.val x⁻¹
  have hr : IsLocallyConstant r := isLocallyConstant_coindV_inv_of_mem_smoothVectors hs
  let O (v : V) : Set (G ⧸ H) := QuotientGroup.mk '' {x | r x = v}
  have hO (v : V) : IsOpen (O v) := QuotientGroup.isOpenMap_coe _ (hr.isOpen_fiber v)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover O hO <| by
    rw [coindSupport_def]
    rintro _ ⟨x, _, rfl⟩
    exact mem_iUnion.2 ⟨r x⁻¹, x⁻¹, rfl, rfl⟩
  refine ⟨insert 0 (t : Set V), t.finite_toSet.insert 0, fun x ↦ ?_⟩
  by_cases hx : f.val x = 0
  · exact ⟨1, 0, .inl rfl, by rw [hx, map_zero]⟩
  obtain ⟨v, hv, y, he, hy⟩ := mem_iUnion₂.1 (ht (coindSupport_mk_inv_mem_iff.2 hx))
  have hm : x * y ∈ H := by simpa only [inv_inv] using QuotientGroup.eq.mp hy.symm
  refine ⟨⟨x * y, hm⟩, v, .inr hv, ?_⟩
  have hcov := f.property ⟨x * y, hm⟩ y⁻¹
  simp only [Subgroup.subtype_apply, mul_inv_cancel_right] at hcov
  exact hcov.trans (congrArg (σ ⟨x * y, hm⟩) he)

end FiniteValues

end Representation
