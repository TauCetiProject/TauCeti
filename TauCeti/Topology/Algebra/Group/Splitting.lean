/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
import TauCeti.Topology.Algebra.Group.CharacterExtension

/-!
# Splitting commutative topological groups along open divisible subgroups and free quotients

A subgroup `D` of a commutative topological group `G` is a *topological direct factor* when
`G ≃ₜ* D × (G ⧸ D)` compatibly with the inclusion of `D` and the quotient map. A continuous
retraction `r : G →ₜ* D` produces such a splitting, `x ↦ (r x, x D)`
(`Subgroup.continuousMulEquivProdQuotientOfRetraction`); its inverse uses the continuous section
`x D ↦ x · (r x)⁻¹` of the quotient map.

Two situations supply the retraction or the section without any further topological input.

* **Open divisible subgroups split.** If `D` is open and divisible, the identity of `D` extends
  to a homomorphism `G → D` because a divisible abelian group is injective (Baer's criterion), and
  the extension is continuous because it is continuous on the open subgroup `D`. Hence `G` is
  isomorphic to `D × (G ⧸ D)` with `G ⧸ D` discrete
  (`Subgroup.exists_continuousMulEquiv_prod_of_isOpen_of_divisible`).
* **Free discrete quotients split.** A surjective continuous homomorphism `q : G →ₜ* F` onto a
  discrete group `F` that is projective as a `ℤ`-module, for instance free abelian, has a
  homomorphic section, continuous because `F` is discrete, and `G ≃ₜ* ker q × F`
  (`ContinuousMonoidHom.exists_continuousMulEquiv_ker_prod_of_surjective`). The kernel of `q` is
  open, since `F` is discrete.

In the structure theory of locally compact abelian groups the first splitting detaches an open
divisible subgroup `ℝᵃ × 𝕋ᵇ` (the identity component) from a group locally isomorphic to a vector
group, and the second splits off the discrete free part of an open surjection onto `ℝⁿ × ℤᵏ`.

## Main definitions

* `Subgroup.continuousMulEquivProdQuotientOfRetraction`: the splitting `G ≃ₜ* D × (G ⧸ D)`
  attached to a continuous retraction onto `D`.

## Main results

* `Subgroup.exists_continuous_retraction_of_isOpen_of_divisible`: an open divisible subgroup is a
  continuous retract.
* `Subgroup.exists_continuousMulEquiv_prod_of_isOpen_of_divisible`: an open divisible subgroup is
  a topological direct factor.
* `ContinuousMonoidHom.exists_rightInverse_of_surjective`: a continuous surjection onto a discrete
  projective group has a continuous homomorphic section.
* `ContinuousMonoidHom.exists_continuousMulEquiv_ker_prod_of_surjective`: the corresponding
  splitting `G ≃ₜ* ker q × F`.

## References

* L. Fuchs, *Infinite abelian groups*, Vol. I, Academic Press (1970), §§20–21 (divisible groups
  are injective and are direct summands).
* N. Bourbaki, *General Topology*, Chapters 1–4, Springer (1989), Chapter III, § 6 (products and
  direct sums of topological groups).
-/

public section

namespace Subgroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Splitting along a continuous retraction.** A continuous homomorphism `r : G →ₜ* D` onto a
subgroup `D` of a commutative topological group that restricts to the identity of `D` identifies
`G` with `D × (G ⧸ D)` as topological groups, through `x ↦ (r x, x D)`. -/
noncomputable def continuousMulEquivProdQuotientOfRetraction (D : Subgroup G) (r : G →ₜ* D)
    (hr : ∀ x : D, r x = x) : G ≃ₜ* D × (G ⧸ D) :=
  ContinuousMulEquiv.kerProdOfRightInverse (QuotientTopGroup.mk D)
    (ContinuousMonoidHom.quotientLift
      { toMonoidHom := MonoidHom.id G / D.subtype.comp r.toMonoidHom
        continuous_toFun := continuous_id.div' (continuous_subtypeVal.comp r.continuous) } D
      fun d hd ↦ by
        simpa [MonoidHom.mem_ker, div_eq_one] using congrArg Subtype.val (hr ⟨d, hd⟩).symm)
    (fun q ↦ QuotientGroup.induction_on q fun x ↦ by
      simp [show ⇑(QuotientTopGroup.mk D) = QuotientGroup.mk from rfl])
    fun x ↦ by
      change x ∈ D ↔ (x : G ⧸ D) = 1
      rw [QuotientGroup.eq_one_iff]

/-- The splitting attached to a retraction `r` pairs `r` with the quotient map. -/
@[simp]
theorem continuousMulEquivProdQuotientOfRetraction_apply (D : Subgroup G) (r : G →ₜ* D)
    (hr : ∀ x : D, r x = x) (x : G) :
    D.continuousMulEquivProdQuotientOfRetraction r hr x = (r x, (x : G ⧸ D)) := by
  ext <;> simp [continuousMulEquivProdQuotientOfRetraction,
    show ⇑(QuotientTopGroup.mk D) = QuotientGroup.mk from rfl]

/-- The inverse of the splitting attached to a retraction `r` sends `(d, x D)` to
`d · (x / r x)`. -/
@[simp]
theorem continuousMulEquivProdQuotientOfRetraction_symm_apply_mk (D : Subgroup G) (r : G →ₜ* D)
    (hr : ∀ x : D, r x = x) (d : D) (x : G) :
    (D.continuousMulEquivProdQuotientOfRetraction r hr).symm (d, (x : G ⧸ D)) =
      d * (x / (r x : G)) := by
  simp [continuousMulEquivProdQuotientOfRetraction]

/-- The splitting attached to a retraction restricts to `d ↦ (d, 1)` on `D`. -/
theorem continuousMulEquivProdQuotientOfRetraction_apply_coe (D : Subgroup G) (r : G →ₜ* D)
    (hr : ∀ x : D, r x = x) (d : D) :
    D.continuousMulEquivProdQuotientOfRetraction r hr d = (d, 1) := by
  rw [continuousMulEquivProdQuotientOfRetraction_apply, hr,
    (QuotientGroup.eq_one_iff (d : G)).mpr d.property]

/-- **Open divisible subgroups are continuous retracts.** If `D` is an open subgroup of a
commutative topological group and every element of `D` has an `n`-th root in `D` for every
`n ≠ 0`, there is a continuous homomorphism `G →ₜ* D` restricting to the identity of `D`. -/
theorem exists_continuous_retraction_of_isOpen_of_divisible (D : Subgroup G)
    (hD : IsOpen (D : Set G)) (hdiv : ∀ (x : D) (n : ℕ), n ≠ 0 → ∃ y : D, y ^ n = x) :
    ∃ r : G →ₜ* D, ∀ x : D, r x = x := by
  have : IsRootableBy D ℕ := ⟨fun x _ hn ↦ hdiv x _ hn⟩
  obtain ⟨r, hrc, hr, -⟩ :=
    (MonoidHom.exists_continuous_domRestrict_eq_iff_of_isOpen (N := ⊥) (MonoidHom.id D) hD).mpr
      ⟨continuous_id, by simp⟩
  exact ⟨⟨r, hrc⟩, fun x ↦ by simpa [MonoidHom.domRestrict_apply] using DFunLike.congr_fun hr x⟩

/-- **Open divisible subgroups split.** If `D` is an open subgroup of a commutative topological
group `G` and every element of `D` has an `n`-th root in `D` for every `n ≠ 0`, then `G` is
isomorphic as a topological group to `D × (G ⧸ D)`, by an isomorphism restricting to
`d ↦ (d, 1)` on `D` whose second component is the quotient map. The quotient `G ⧸ D` is discrete
(`QuotientGroup.discreteTopology`). -/
theorem exists_continuousMulEquiv_prod_of_isOpen_of_divisible (D : Subgroup G)
    (hD : IsOpen (D : Set G)) (hdiv : ∀ (x : D) (n : ℕ), n ≠ 0 → ∃ y : D, y ^ n = x) :
    ∃ e : G ≃ₜ* D × (G ⧸ D), (∀ d : D, e d = (d, 1)) ∧ ∀ x : G, (e x).2 = x := by
  obtain ⟨r, hr⟩ := D.exists_continuous_retraction_of_isOpen_of_divisible hD hdiv
  exact ⟨D.continuousMulEquivProdQuotientOfRetraction r hr,
    D.continuousMulEquivProdQuotientOfRetraction_apply_coe r hr, fun x ↦ by simp⟩

end Subgroup

namespace ContinuousMonoidHom

variable {G F : Type*} [CommGroup G] [TopologicalSpace G] [CommGroup F] [TopologicalSpace F]
  [DiscreteTopology F] [Module.Projective ℤ (Additive F)]

/-- **Sections onto discrete projective groups.** A surjective continuous homomorphism from a
commutative topological group onto a discrete group `F` that is projective as a `ℤ`-module, for
instance free abelian, has a continuous homomorphic section. -/
theorem exists_rightInverse_of_surjective (q : G →ₜ* F) (hq : Function.Surjective q) :
    ∃ s : F →ₜ* G, Function.RightInverse s q := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property
    (MonoidHom.toAdditive (q : G →* F)).toIntLinearMap LinearMap.id hq
  refine ⟨⟨MonoidHom.toAdditive.symm h.toAddMonoidHom, continuous_of_discreteTopology⟩,
    fun t ↦ ?_⟩
  simpa using congrArg Additive.toMul (LinearMap.congr_fun hh (Additive.ofMul t))

/-- **Free discrete quotients split.** A surjective continuous homomorphism `q` from a commutative
topological group `G` onto a discrete group `F` that is projective as a `ℤ`-module, for instance
free abelian, splits: `G` is isomorphic as a topological group to `ker q × F`, by an isomorphism
whose second component is `q`. -/
theorem exists_continuousMulEquiv_ker_prod_of_surjective [IsTopologicalGroup G] (q : G →ₜ* F)
    (hq : Function.Surjective q) :
    ∃ e : G ≃ₜ* (q : G →* F).ker × F, ∀ x : G, (e x).2 = q x := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective hq
  exact ⟨ContinuousMulEquiv.kerProdOfRightInverse q s hs fun _ ↦ MonoidHom.mem_ker,
    ContinuousMulEquiv.kerProdOfRightInverse_apply_snd q s hs _⟩

end ContinuousMonoidHom
