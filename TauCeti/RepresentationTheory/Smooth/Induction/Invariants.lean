/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.DFinsupp.Basic
public import TauCeti.RepresentationTheory.Coinduced.Invariants
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation
import Mathlib.CategoryTheory.Adjunction.Unique
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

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

For an open quotient map `φ : G → Q` whose restriction to `H` is still an open quotient map, the
invariants of `Ind_H^G W` under the kernel of `φ`, for a smooth representation `W` of `H`, are the
invariants of `W` under `H ∩ ker φ`, again by evaluation at `1`, and this is an isomorphism of
representations of `Q`, natural in `W`
(`TauCeti.SmoothRep.indFunctorCompKerInvariantsFunctorIso`). Here neither the kernel nor `H` need be
open. If moreover `γ` is an element of the kernel with `γ⁻¹ H γ ≤ H`, for instance any element of
the kernel if `H` is normal, then evaluation at `γ` sends the larger space of invariants of
`Ind_H^G W` under `H ∩ ker φ` to the invariants of `W` under `H ∩ ker φ`, and is `Q`-equivariant
(`TauCeti.SmoothRep.indKerInvariantsEval`).

## Main definitions

* `Representation.invariantsSmoothVectorsCoindEquiv σ hK hc`: for `K` open, the isomorphism
  `(Ind_H^G σ)^K ≃ ∏_q σ^{H ∩ c q K (c q)⁻¹}`, `f ↦ (q ↦ f (c q))`.
* `Representation.invariantsSmoothVectorsCoindEquivOfMulEqUniv σ hK hHK`: for `K` open and
  `G = H K`, the isomorphism `(Ind_H^G σ)^K ≃ σ^{H ∩ K}`, `f ↦ f 1`.
* `Representation.invariantsCompactInductionEquiv σ hKo hKc hc`: for `K` compact open, the
  isomorphism `(c-Ind_H^G σ)^K ≃ ⨁_q σ^{H ∩ c q K (c q)⁻¹}`, `f ↦ (q ↦ f (c q))`.
* `TauCeti.SmoothRep.indFunctorCompKerInvariantsFunctorIso`: the invariants of the smooth induction
  of a smooth representation under the kernel of `φ : G → Q`, as smooth representations of `Q`.
* `TauCeti.SmoothRep.indKerInvariantsEval`: for `γ` in the kernel of `φ` with `γ⁻¹ H γ ≤ H`, the map
  `f ↦ f γ` from the invariants of `Ind_H^G W` under `H ∩ ker φ` to those of `W`.

## Main results

* `Representation.isCompact_coindSupport_iff_finite`: for `K` compact open, a `K`-invariant
  coinduced function has compact support modulo `H` if and only if it is nonzero at only
  finitely many representatives.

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

end Representation

/-! ### Invariants under the kernel of a homomorphism -/

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe w u v v'

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]
  {Q : Type v'} [Group Q] [TopologicalSpace Q] {φ : G →ₜ* Q} (hφ : IsOpenQuotientMap φ)
  {H : Subgroup G}
  (hφH : IsOpenQuotientMap (φ.comp (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)))

/-- **Invariants of a smooth induction.** Let `φ : G → Q` be an open quotient map whose restriction
to the subgroup `H` is still an open quotient map onto `Q`, and let `W` be a smooth representation
of `H`. Then the invariants of `Ind_H^G W` under `ker φ` are the invariants of `W` under
`H ∩ ker φ`, as representations of `Q`: both functors are right adjoint to the restriction from `Q`
to `H`. The isomorphism evaluates an invariant function at `1`
(`coe_indFunctorCompKerInvariantsFunctorIso_hom_app_hom_hom_apply`). -/
noncomputable def indFunctorCompKerInvariantsFunctorIso :
    indFunctor.{u, v, w} A H ⋙ kerInvariantsFunctor A φ hφ ≅ kerInvariantsFunctor A _ hφH :=
  (((resKerInvariantsAdjunction A φ hφ).comp (resIndAdjunction A H)).ofNatIsoLeft
    (resFunctorCompIso A φ _)).rightAdjointUniq (resKerInvariantsAdjunction A _ hφH)

/-- `indFunctorCompKerInvariantsFunctorIso` evaluates an invariant function at `1`. -/
@[simp↓]
theorem coe_indFunctorCompKerInvariantsFunctorIso_hom_app_hom_hom_apply
    (W : SmoothRep.{max v w} A H)
    (f : ((kerInvariantsFunctor A φ hφ).obj ((indFunctor.{u, v, w} A H).obj W)).obj) :
    Subtype.val (p := (· ∈ invariants (W.obj.ρ.comp
        ((φ.comp ⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* Q) : H →* Q).ker.subtype)))
      (((indFunctorCompKerInvariantsFunctorIso hφ hφH).hom.app W).hom.hom f) =
        f.val.val.val 1 := by
  let i : H →ₜ* G := ⟨H.subtype, continuous_subtypeVal⟩
  let V := (indFunctor.{u, v, w} A H).obj W
  -- Both sides are the values at `f` of the counits of the two adjunctions.
  have h := Adjunction.rightAdjointUniq_hom_app_counit
    (((resKerInvariantsAdjunction A φ hφ).comp (resIndAdjunction.{u, v, w} A H)).ofNatIsoLeft
      (resFunctorCompIso A φ i)) (resKerInvariantsAdjunction A _ hφH) W
  have hc : (((resKerInvariantsAdjunction A φ hφ).comp
      (resIndAdjunction.{u, v, w} A H)).ofNatIsoLeft (resFunctorCompIso A φ i)).counit.app W =
      (resFunctorCompIso A φ i).inv.app ((kerInvariantsFunctor A φ hφ).obj V) ≫
        (resFunctor A i).map ((resKerInvariantsAdjunction A φ hφ).counit.app V) ≫
          (resIndAdjunction A H).counit.app W := by
    rw [Adjunction.ofNatIsoLeft_counit, NatTrans.comp_app, Functor.whiskerLeft_app]
    exact congrArg (_ ≫ ·) (Adjunction.comp_counit_app (resKerInvariantsAdjunction A φ hφ)
      (resIndAdjunction.{u, v, w} A H) W)
  rw [hc] at h
  replace h := ((resKerInvariantsAdjunction A _ hφH).homEquiv_counit _ _ _).trans h
  -- The lemmas on values are composed as terms: `indFunctor`, `resFunctor` and
  -- `kerInvariantsFunctor` in the types of the vectors block `rw`.
  refine (resKerInvariantsAdjunction_homEquiv_symm_apply_hom_hom_apply A _ hφH _ f).symm.trans
    (congr(($h).hom.hom f).trans ((comp_hom_hom_apply _ _ _).trans
      ((comp_hom_hom_apply _ _ _).trans ?_)))
  refine (congrArg ((resIndAdjunction A H).counit.app W).hom.hom
      ((resFunctor_map_hom_hom_apply i ((resKerInvariantsAdjunction A φ hφ).counit.app V) _).trans
        (congrArg ((resKerInvariantsAdjunction A φ hφ).counit.app V).hom.hom
          (resFunctorCompIso_inv_app_hom_hom_apply A φ i _ f)))).trans ?_
  refine (resIndAdjunction_counit_app_hom_hom_apply W
    (((resKerInvariantsAdjunction A φ hφ).counit.app V).hom.hom f)).trans ?_
  exact congr(($(resKerInvariantsAdjunction_counit_app_hom_hom_apply A φ hφ V f)).val.val 1)

/-- The inverse of `indFunctorCompKerInvariantsFunctorIso` sends an invariant vector `x` to the
function with value `x` at `1`. -/
@[simp↓]
theorem indFunctorCompKerInvariantsFunctorIso_inv_app_hom_hom_apply_one
    (W : SmoothRep.{max v w} A H) (x : invariants (W.obj.ρ.comp
      ((φ.comp ⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* Q) : H →* Q).ker.subtype)) :
    Subtype.val (Subtype.val (p := (· ∈ (W.obj.ρ.coind H.subtype).smoothVectors.toSubmodule))
      (Subtype.val (p := (· ∈ invariants (((indFunctor.{u, v, w} A H).obj W).obj.ρ.comp
        (φ : G →* Q).ker.subtype)))
          (((indFunctorCompKerInvariantsFunctorIso.{w} hφ hφH).inv.app W).hom.hom x))) 1 =
      x.val := by
  let f : ((kerInvariantsFunctor A φ hφ).obj ((indFunctor.{u, v, w} A H).obj W)).obj :=
    ((indFunctorCompKerInvariantsFunctorIso.{w} hφ hφH).inv.app W).hom.hom x
  have h1 := coe_indFunctorCompKerInvariantsFunctorIso_hom_app_hom_hom_apply hφ hφH W f
  have h2 := (indFunctorCompKerInvariantsFunctorIso.{w} (A := A) hφ hφH).inv_hom_id_app W
  refine h1.symm.trans (congrArg Subtype.val ?_)
  -- The rewrites below need `x` as a vector of the value of the functor.
  let y : ((kerInvariantsFunctor A _ hφH).obj W).obj := x
  have h3 := congr(($h2).hom.hom y)
  rwa [comp_hom_hom_apply, id_hom_hom_apply] at h3

/-- The inverse of `indFunctorCompKerInvariantsFunctorIso` sends an invariant vector `x` to the
function with value `W.obj.ρ h x` at `h * k`, for `h` in `H` and `k` in the kernel of `φ`. -/
theorem indFunctorCompKerInvariantsFunctorIso_inv_app_hom_hom_apply_mul
    (W : SmoothRep.{max v w} A H) (x : invariants (W.obj.ρ.comp
      ((φ.comp ⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* Q) : H →* Q).ker.subtype)) (h : H) {k : G}
    (hk : φ k = 1) :
    Subtype.val (Subtype.val (p := (· ∈ (W.obj.ρ.coind H.subtype).smoothVectors.toSubmodule))
      (Subtype.val (p := (· ∈ invariants (((indFunctor.{u, v, w} A H).obj W).obj.ρ.comp
        (φ : G →* Q).ker.subtype)))
          (((indFunctorCompKerInvariantsFunctorIso.{w} hφ hφH).inv.app W).hom.hom x))) (h * k) =
      W.obj.ρ h x.val := by
  have key (f : ((kerInvariantsFunctor A φ hφ).obj ((indFunctor.{u, v, w} A H).obj W)).obj) :
      f.val.val.val (h * k) = W.obj.ρ h (f.val.val.val 1) := by
    simpa using W.obj.ρ.coindV_val_mul_mul_of_mem_invariants (K := (φ : G →* Q).ker)
      (Subrepresentation.mem_invariants_toRepresentation_comp_iff.1 f.property) h 1
      (MonoidHom.mem_ker.2 (by simpa using hk))
  exact (key _).trans <| congrArg (W.obj.ρ h) <|
    indFunctorCompKerInvariantsFunctorIso_inv_app_hom_hom_apply_one hφ hφH W x

/-- An induced function that is invariant under the elements of `H` in the kernel of `φ` is
invariant under right translation by them. -/
private theorem kerInvariantsFunctor_obj_indFunctor_apply_mul (W : SmoothRep.{max v w} A H)
    (f : ((kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
        ((indFunctor.{u, v, w} A H).obj W))).obj) (g : G) {m : H} (hm : φ m = 1) :
    f.val.val.val (g * m) = f.val.val.val g :=
  have hm' : (φ.comp ⟨H.subtype, continuous_subtypeVal⟩ : H →* Q) m = 1 := by
    simpa [TauCeti.ContinuousMonoidHom.mk_subtype_eq_subgroupSubtype] using hm
  -- `rw` cannot use the lemma on the action on a value of `resFunctor`: the action on the induced
  -- representation has another form in the goal.
  (indFunctor_obj_ρ_apply_val_val W (m : G) f.val g).symm.trans <|
    congr(($(resFunctor_obj_obj_ρ_apply ⟨H.subtype, continuous_subtypeVal⟩
      ((indFunctor.{u, v, w} A H).obj W) m) f.val).val.val g).symm.trans
        congr(($((mem_invariants _ _).1 f.property ⟨m, MonoidHom.mem_ker.2 hm'⟩)).val.val g)

/-- Let `f` be an induced function that is invariant under the elements of `H` in the kernel of `φ`,
and let `γ` be in the kernel of `φ` with `γ⁻¹ H γ ≤ H`. Then the value at `γ` is equivariant for the
right translations by `H`. -/
private theorem kerInvariantsFunctor_obj_indFunctor_apply_mul_of_conj_mem
    (W : SmoothRep.{max v w} A H)
    (f : ((kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
        ((indFunctor.{u, v, w} A H).obj W))).obj) {γ : G} (hγ : φ γ = 1)
    (hγH : ∀ h ∈ H, γ⁻¹ * h * γ ∈ H) (h : H) :
    f.val.val.val (γ * h) = W.obj.ρ h (f.val.val.val γ) := by
  let m : H := ⟨(h : G)⁻¹ * (γ⁻¹ * h * γ), H.mul_mem (H.inv_mem h.property) (hγH h h.property)⟩
  refine (kerInvariantsFunctor_obj_indFunctor_apply_mul hφH W f (γ * h) (m := m)
    (by simp [m, hγ])).symm.trans ?_
  refine Eq.trans ?_ (Representation.mem_coindV.1 f.val.val.property h γ)
  exact congrArg f.val.val.val (by simp [m, mul_assoc])

/-- The element `h` of `H` acts on the value at `γ` of an induced function that is invariant under
`H ∩ ker φ`, for `γ` in the kernel of `φ` with `γ⁻¹ H γ ≤ H`, as it acts on the function through
`Q`. -/
private theorem res_kerInvariantsFunctor_obj_indFunctor_ρ_apply (W : SmoothRep.{max v w} A H)
    (f : ((kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
        ((indFunctor.{u, v, w} A H).obj W))).obj) {γ : G} (hγ : φ γ = 1)
    (hγH : ∀ h ∈ H, γ⁻¹ * h * γ ∈ H) (h : H) :
    Subtype.val (Subtype.val (p := (· ∈ (W.obj.ρ.coind H.subtype).smoothVectors.toSubmodule))
      (Subtype.val (p := (· ∈ invariants (((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
        ((indFunctor.{u, v, w} A H).obj W)).obj.ρ.comp
          ((φ.comp ⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* Q) : H →* Q).ker.subtype)))
        (((resFunctor A (φ.comp ⟨H.subtype, continuous_subtypeVal⟩)).obj
          ((kerInvariantsFunctor A _ hφH).obj ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
            ((indFunctor.{u, v, w} A H).obj W)))).obj.ρ h f))) γ =
      W.obj.ρ h (f.val.val.val γ) := by
  let i : H →ₜ* G := ⟨H.subtype, continuous_subtypeVal⟩
  let V := (indFunctor.{u, v, w} A H).obj W
  -- The action through `Q` is right translation by `h`. The lemmas on the action are composed as
  -- terms: `resFunctor` and `kerInvariantsFunctor` in the types of the vectors block `rw`.
  refine congr(($(resFunctor_obj_obj_ρ_apply (φ.comp i)
    ((kerInvariantsFunctor A _ hφH).obj ((resFunctor A i).obj V)) h) f).val.val.val γ).trans ?_
  refine congr(($(Rep.coe_kerInvariants_ρ_apply _ hφH.surjective
    ((resFunctor A i).obj V).obj h f)).val.val γ).trans ?_
  refine congr(($(resFunctor_obj_obj_ρ_apply i V h) f.val).val.val γ).trans ?_
  exact (indFunctor_obj_ρ_apply_val_val W (h : G) f.val γ).trans
    (kerInvariantsFunctor_obj_indFunctor_apply_mul_of_conj_mem hφH W f hγ hγH h)

/-- The component at `W` of `indKerInvariantsEval`. -/
private noncomputable def indKerInvariantsEvalApp (γ : (φ : G →* Q).ker)
    (hγH : ∀ h ∈ H, (γ : G)⁻¹ * h * γ ∈ H) (W : SmoothRep.{max v w} A H) :
    (kerInvariantsFunctor A _ hφH).obj ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
      ((indFunctor.{u, v, w} A H).obj W)) ⟶ (kerInvariantsFunctor A _ hφH).obj W :=
  (resKerInvariantsAdjunction A _ hφH).homEquiv _ _ <| ObjectProperty.homMk <| Rep.ofHom
    ⟨{ toFun f := f.val.val.val γ
       map_add' _ _ := rfl
       map_smul' _ _ := rfl }, fun h ↦ LinearMap.ext fun f ↦
      res_kerInvariantsFunctor_obj_indFunctor_ρ_apply hφH W f
        (by simpa using MonoidHom.mem_ker.1 γ.property) hγH h⟩

/-- The map `indKerInvariantsEvalApp` evaluates an invariant function at `γ`. -/
private theorem coe_indKerInvariantsEvalApp_hom_hom_apply (γ : (φ : G →* Q).ker)
    (hγH : ∀ h ∈ H, (γ : G)⁻¹ * h * γ ∈ H) (W : SmoothRep.{max v w} A H)
    (f : ((kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
        ((indFunctor.{u, v, w} A H).obj W))).obj) :
    Subtype.val (p := (· ∈ invariants (W.obj.ρ.comp
        ((φ.comp ⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* Q) : H →* Q).ker.subtype)))
      ((indKerInvariantsEvalApp hφH γ hγH W).hom.hom f) = f.val.val.val γ :=
  coe_resKerInvariantsAdjunction_homEquiv_apply_hom_hom_apply A _ hφH
    (M := (kerInvariantsFunctor A _ hφH).obj ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
      ((indFunctor.{u, v, w} A H).obj W))) _ f

/-- **Evaluation of invariant induced functions at an element of the kernel.** Let `γ` be in the
kernel of `φ` with `γ⁻¹ H γ ≤ H`, for instance any element of the kernel if `H` is normal in `G`
(`Subgroup.Normal.conj_mem'`). For smooth representations `W` of `H`, evaluation at `γ` is a
`Q`-equivariant map, natural in `W`, from the invariants of `Ind_H^G W` under `H ∩ ker φ` to those
of `W`. -/
noncomputable def indKerInvariantsEval (γ : (φ : G →* Q).ker)
    (hγH : ∀ h ∈ H, (γ : G)⁻¹ * h * γ ∈ H) :
    indFunctor.{u, v, w} A H ⋙ resFunctor A ⟨H.subtype, continuous_subtypeVal⟩ ⋙
      kerInvariantsFunctor A _ hφH ⟶ kerInvariantsFunctor A _ hφH where
  app W := indKerInvariantsEvalApp.{w, u, v, v'} hφH γ hγH W
  naturality W W' g := hom_ext_apply fun f ↦ by
    let i : H →ₜ* G := ⟨H.subtype, continuous_subtypeVal⟩
    let gInd := (indFunctor.{u, v, w} A H).map g
    rw [comp_hom_hom_apply, comp_hom_hom_apply]
    -- Both sides are `g (f γ)`. The restriction to `H` in the types blocks `rw` with the lemmas on
    -- values.
    refine Subtype.ext ((coe_indKerInvariantsEvalApp_hom_hom_apply hφH γ hγH W'
      (((kerInvariantsFunctor A _ hφH).map ((resFunctor A i).map gInd)).hom.hom f)).trans ?_)
    refine congr(($(coe_kerInvariantsFunctor_map_hom_hom_apply A _ hφH ((resFunctor A i).map gInd)
      f)).val.val γ).trans ?_
    refine congr(($(resFunctor_map_hom_hom_apply i gInd f.val)).val.val γ).trans ?_
    refine (indFunctor_map_hom_hom_apply_val_val g f.val γ).trans (Eq.symm ?_)
    exact (coe_kerInvariantsFunctor_map_hom_hom_apply A _ hφH g _).trans
      (congrArg g.hom.hom (coe_indKerInvariantsEvalApp_hom_hom_apply hφH γ hγH W f))

/-- The map `indKerInvariantsEval` evaluates an invariant function at `γ`. -/
@[simp↓]
theorem coe_indKerInvariantsEval_app_hom_hom_apply (γ : (φ : G →* Q).ker)
    (hγH : ∀ h ∈ H, (γ : G)⁻¹ * h * γ ∈ H) (W : SmoothRep.{max v w} A H)
    (f : ((kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
        ((indFunctor.{u, v, w} A H).obj W))).obj) :
    Subtype.val (p := (· ∈ invariants (W.obj.ρ.comp
        ((φ.comp ⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* Q) : H →* Q).ker.subtype)))
      (((indKerInvariantsEval hφH γ hγH).app W).hom.hom f) = f.val.val.val γ :=
  coe_indKerInvariantsEvalApp_hom_hom_apply hφH γ hγH W f

end TauCeti.SmoothRep
