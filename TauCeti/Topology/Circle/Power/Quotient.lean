/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Residual circle groups

Write `Cₙ` for the kernel of the `n`-th power map on the circle `𝕋`. For `n ≠ 0`, the map
`[z] ↦ zⁿ` identifies the topological group `𝕋/Cₙ` with `𝕋`. This is the convention for viewing
the residual action after taking homotopy fixed points, homotopy orbits or the Tate construction
for `Cₙ` as a circle action.

* `Circle.powQuotientEquiv` gives this isomorphism without choosing a branch of the root.
* `Circle.powKerQuotientEquiv` identifies the residual subgroup `Cₙₘ/Cₙ` with `Cₘ`.
* `Circle.powQuotientEquiv_mapOfLE` identifies the projection `𝕋/Cₙ → 𝕋/Cₙₘ` with the
  `m`-th power on the circle.
* `Circle.powQuotientEquiv_trans` shows that the identification for `nm` agrees with applying
  the identifications for `n` and `m` in succession, via the third isomorphism theorem.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018),
  §§I.1–I.2 and II.1.
-/

public noncomputable section

namespace Circle

/-- The subgroup `Cₙ` of `n`-th roots of unity in the circle. At `n = 0` this is the whole
circle. -/
abbrev powKer (n : ℕ) : Subgroup Circle := (powMonoidHom (α := Circle) n).ker

/-- Membership in the subgroup of `n`-th roots of unity. -/
theorem mem_powKer {n : ℕ} {z : Circle} : z ∈ powKer n ↔ z ^ n = 1 := by
  rw [powKer, MonoidHom.mem_ker, powMonoidHom_apply]

/-- Inclusion of the subgroups of roots of unity for a divisibility relation. -/
theorem powKer_le_of_dvd {n k : ℕ} (h : n ∣ k) : powKer n ≤ powKer k := by
  obtain ⟨m, rfl⟩ := h
  intro z hz
  rw [mem_powKer] at hz ⊢
  rw [pow_mul, hz, one_pow]

variable (n : ℕ) [NeZero n]

/-- The `n`-th power identifies the residual circle `𝕋/Cₙ` with `𝕋` as a topological group. -/
def powQuotientEquiv : Circle ⧸ powKer n ≃ₜ* Circle :=
  ContinuousMulEquiv.quotientKerEquivOfSurjective (powMonoidHom (α := Circle) n)
    (isQuotientCoveringMap_npow n).toIsQuotientMap.isStrictMap
    (isQuotientCoveringMap_npow n).surjective

/-- On representatives the identification of the residual circle is the power map. -/
@[simp]
theorem powQuotientEquiv_mk (z : Circle) :
    powQuotientEquiv n (z : Circle ⧸ powKer n) = z ^ n :=
  ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk (powMonoidHom (α := Circle) n)
    (isQuotientCoveringMap_npow n).toIsQuotientMap.isStrictMap
    (isQuotientCoveringMap_npow n).surjective z

/-- The inverse returns the class of any `n`-th root. -/
@[simp]
theorem powQuotientEquiv_symm_pow (z : Circle) :
    (powQuotientEquiv n).symm (z ^ n) = (z : Circle ⧸ powKer n) :=
  (powQuotientEquiv n).symm_apply_eq.mpr (powQuotientEquiv_mk n z).symm

variable (m : ℕ)

/-- Under the power identification, the image of `Cₙₘ` in the residual circle is `Cₘ`. -/
theorem map_powKer_powQuotientEquiv :
    ((powKer (n * m)).map (QuotientGroup.mk' (powKer n))).map
      (powQuotientEquiv n).toMulEquiv.toMonoidHom = powKer m := by
  have hcomp : (powQuotientEquiv n).toMulEquiv.toMonoidHom.comp
      (QuotientGroup.mk' (powKer n)) = powMonoidHom n :=
    MonoidHom.ext (powQuotientEquiv_mk n)
  have hker : powKer (n * m) = (powKer m).comap (powMonoidHom n) := by
    ext z
    rw [Subgroup.mem_comap, mem_powKer, mem_powKer, powMonoidHom_apply, pow_mul]
  rw [Subgroup.map_map, hcomp, hker]
  exact Subgroup.map_comap_eq_self_of_surjective (f := powMonoidHom (α := Circle) n)
    (isQuotientCoveringMap_npow n).surjective _

/-- The residual group `Cₙₘ/Cₙ` identifies with `Cₘ` by the same `n`-th power map. -/
def powKerQuotientEquiv :
    powKer (n * m) ⧸ (powKer n).subgroupOf (powKer (n * m)) ≃ₜ* powKer m :=
  (Subgroup.quotientSubgroupOfEquivMapOfLe (powKer_le_of_dvd (dvd_mul_right n m))).trans
    ((powQuotientEquiv n).ofSubgroups _ _ (map_powKer_powQuotientEquiv n m))

/-- On `Cₙₘ` the residual quotient isomorphism takes the class of `z` to `zⁿ`. -/
@[simp]
theorem coe_powKerQuotientEquiv_mk (z : powKer (n * m)) :
    (powKerQuotientEquiv n m (QuotientGroup.mk z) : Circle) = (z : Circle) ^ n := by
  rw [powKerQuotientEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.coe_ofSubgroups_apply,
    Subgroup.coe_quotientSubgroupOfEquivMapOfLe_mk, powQuotientEquiv_mk]

/-- The inverse takes an `m`-th root of unity to the class of any of its `n`-th roots. -/
theorem powKerQuotientEquiv_symm_eq_mk_iff (y : powKer m) (z : powKer (n * m)) :
    (powKerQuotientEquiv n m).symm y = QuotientGroup.mk z ↔ (y : Circle) = (z : Circle) ^ n := by
  rw [ContinuousMulEquiv.symm_apply_eq, ← Subtype.coe_inj, coe_powKerQuotientEquiv_mk]

variable [NeZero m]

/-- In the power coordinates, quotienting the residual circle by `Cₘ` raises to the `m`-th power. -/
theorem powQuotientEquiv_mapOfLE (x : Circle ⧸ powKer n) :
    powQuotientEquiv (n * m)
      (TauCeti.QuotientGroup.mapOfLE (powKer_le_of_dvd (dvd_mul_right n m)) x) =
    powQuotientEquiv n x ^ m := by
  induction x using QuotientGroup.induction_on with
  | H z => rw [TauCeti.QuotientGroup.mapOfLE_mk, powQuotientEquiv_mk, powQuotientEquiv_mk, pow_mul]

/-- The inverse power identifications intertwine the `m`-th power with the quotient projection. -/
theorem mapOfLE_powQuotientEquiv_symm (z : Circle) :
    TauCeti.QuotientGroup.mapOfLE (powKer_le_of_dvd (dvd_mul_right n m))
      ((powQuotientEquiv n).symm z) = (powQuotientEquiv (n * m)).symm (z ^ m) := by
  rw [ContinuousMulEquiv.eq_symm_apply, powQuotientEquiv_mapOfLE,
    ContinuousMulEquiv.apply_symm_apply]

/-- The two identifications of `(𝕋/Cₙ)/(Cₙₘ/Cₙ)` with `𝕋` coincide. One uses the `n`-th power
on the first quotient and then the `m`-th power. The other passes directly to `𝕋/Cₙₘ`. -/
theorem powQuotientEquiv_trans :
    ((powQuotientEquiv n).quotientCongr _ _ (map_powKer_powQuotientEquiv n m)).trans
      (powQuotientEquiv m) =
    (Subgroup.quotientQuotientContinuousMulEquiv _ _
      (powKer_le_of_dvd (dvd_mul_right n m))).trans (powQuotientEquiv (n * m)) := by
  ext x : 1
  induction x using QuotientGroup.induction_on with
  | H x =>
    induction x using QuotientGroup.induction_on with
    | H z =>
      simp only [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.quotientCongr_mk,
        Subgroup.quotientQuotientContinuousMulEquiv_mk, powQuotientEquiv_mk, pow_mul]

end Circle
