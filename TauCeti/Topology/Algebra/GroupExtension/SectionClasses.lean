/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.NonabelianH1
public import TauCeti.Topology.Algebra.GroupExtension.Pullback

/-!
# Restriction of continuous section classes

A map from an extension `T` of `G` to an extension `S` of `Q` identifying the kernels
lets us restrict continuous splittings modulo kernel conjugacy. The compactness and separation
hypotheses ensure that the algebraic pullback comparison is a homeomorphism.

For restriction to a decomposition group, `q : G →* Q` is the map on Galois groups and
`φ` is the comparison on arithmetic fundamental groups. `restrictOfPullback_mk_eq_mk_iff`
tests the local condition in the global group, without inverting the comparison. Conjugating
`φ` there does not change the map on classes, even when it changes `q`.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definition 1.1.
* D. Harari and J. Stix, *Descent obstruction and fundamental exact sequence*, Introduction.
-/

public section

namespace GroupExtension.ContinuousConjClasses

variable {N E Q N' E' G : Type*} [Group N] [Group E] [Group Q] [Group N'] [Group E'] [Group G]
  [TopologicalSpace Q] [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace E']
  [CompactSpace E'] [T2Space G] [T2Space E]
  {S : GroupExtension N E Q} (q : G →* Q) (T : GroupExtension N' E' G)
  (φ : E' →* E) (e : N' ≃* N) (hinl : φ.comp T.inl = S.inl.comp e.toMonoidHom)
  (hπ : S.rightHom.comp φ = q.comp T.rightHom) (hT : Continuous T.rightHom)
  (hφ : Continuous φ) (hq : Continuous q)

/-- Restrict continuous section classes along a map of extensions inducing an isomorphism
on kernels. -/
noncomputable def restrictOfPullback : S.ContinuousConjClasses → T.ContinuousConjClasses :=
  lift (fun s hs ↦ mk (s.restrictOfPullback q T φ e hinl hπ)
    ((s.continuous_restrictOfPullback_iff q T φ e hinl hπ hT hφ).mpr (hs.comp hq)))
    fun _ _ _ _ h ↦ mk_eq_mk_iff.mpr (h.restrictOfPullback q T φ e hinl hπ)

/-- The restriction of a class is represented by the restriction of any representative. -/
@[simp]
theorem restrictOfPullback_mk (s : S.Splitting) (hs : Continuous s) :
    (mk s hs).restrictOfPullback q T φ e hinl hπ hT hφ hq =
      mk (s.restrictOfPullback q T φ e hinl hπ)
        ((s.continuous_restrictOfPullback_iff q T φ e hinl hπ hT hφ).mpr (hs.comp hq)) := by
  rw [restrictOfPullback, lift_mk]

/-- A local representative gives the restricted class precisely when one global kernel
conjugation identifies its image with the global representative along `q`. -/
theorem restrictOfPullback_mk_eq_mk_iff (s : S.Splitting) (hs : Continuous s)
    (t : T.Splitting) (ht : Continuous t) :
    (mk s hs).restrictOfPullback q T φ e hinl hπ hT hφ hq = mk t ht ↔
      ∃ n : N, ∀ g, s (q g) = S.inl n * φ (t g) * (S.inl n)⁻¹ := by
  rw [restrictOfPullback_mk, mk_eq_mk_iff, Splitting.isConj_restrictOfPullback_iff]

/-- After fixing the source and target extensions, two comparisons related by inner
conjugation in the target total group induce the same restriction on classes. -/
theorem restrictOfPullback_eq_of_conj {q' : G →* Q} {φ' : E' →* E} {e' : N' ≃* N}
    (hinl' : φ'.comp T.inl = S.inl.comp e'.toMonoidHom)
    (hπ' : S.rightHom.comp φ' = q'.comp T.rightHom) (hφ' : Continuous φ') (hq' : Continuous q')
    (b : E) (hb : ∀ x, φ' x = b * φ x * b⁻¹) :
    restrictOfPullback q' T φ' e' hinl' hπ' hT hφ' hq' =
      restrictOfPullback q T φ e hinl hπ hT hφ hq := by
  funext c
  induction c using induction_on with
  | mk s hs =>
    rw [restrictOfPullback_mk, restrictOfPullback_mk, mk_eq_mk_iff]
    exact s.isConj_restrictOfPullback_of_conj q T φ e hinl hπ hinl' hπ' b hb

end GroupExtension.ContinuousConjClasses
