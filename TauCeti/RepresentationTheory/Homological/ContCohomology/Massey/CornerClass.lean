/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Massey.Dwyer
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.MulAction.Discrete

/-!
# The value of a defining system is minus the pulled-back corner class

Let `Γ` be a topological group, `R` a discrete ring with trivial `Γ`-action, `n ≥ 1`, `U = Uₙ₊₁(R)`
and `Z` its centre. The corner extension `1 → R → U → U/Z → 1` has a class `u ∈ H²(U/Z, R)`
(`TauCeti.UpperUnitriangularGroup.cornerExtensionClass`), a class of Mathlib's group cohomology of
the discrete group `U/Z`. A continuous homomorphism `β : Γ → U/Z` pulls it back to the class
`β*u` in the explicit continuous cohomology `H²(Γ, R)`
(`TauCeti.ContCohomology.pullbackCornerExtensionClass`): the explicit `H²` of the discrete group
`U/Z` is its group cohomology (`TauCeti.ContCohomology.explicitH2AddEquivGroupCohomology`), and
continuous cohomology is contravariant in the group (`TauCeti.ContCohomology.explicitMap2`). The
class `β*u` is represented by the pullback of the corner factor set,
`(g, h) ↦ ∑_{0 < m < n} β(g)₀ₘ β(h)_{mn}`, read on representatives of `β g` and `β h`
(`TauCeti.ContCohomology.pullbackCornerExtensionClass_eq_H2pi`).

This is the second half of Dwyer's correspondence: the value of a defining system `D` is a
continuous `2`-cocycle (`TauCeti.ContCohomology.DefiningSystem.value_mem_Z2`) whose class is
`-β*u` for the homomorphism `β = D.toQuotientLift` attached to `D`
(`TauCeti.ContCohomology.DefiningSystem.H2pi_value_eq_neg_pullbackCornerExtensionClass`). The sign
is Kraines': for `n = 2` the value is `-χ₀ ∪ χ₁`, while `β*u` is the class of the factor set
`χ₀(g) χ₁(h)` of the Heisenberg group. With the first half
(`TauCeti.ContCohomology.DefiningSystem.quotientLiftEquiv`), this rewrites Dwyer's criterion for
containing zero in terms of the pulled-back extension: the Massey product of `χ` contains zero
exactly when `β*u = 0` for some continuous `β` with adjacent entries `χ`
(`TauCeti.ContCohomology.masseyContainsZero_iff_exists_pullbackCornerExtensionClass_eq_zero`).
The quantifier is over lifts: one lift `β` can have `β*u ≠ 0` while another has `β*u = 0`.

## Main declarations

* `TauCeti.ContCohomology.pullbackCornerExtensionClass`: the class `β*u ∈ H²(Γ, R)`.
* `TauCeti.ContCohomology.DefiningSystem.H2pi_value_eq_neg_pullbackCornerExtensionClass`: the
  class of the value of `D` is `-β*u` for `β = D.toQuotientLift`.
* `TauCeti.ContCohomology.masseyContainsZero_iff_exists_pullbackCornerExtensionClass_eq_zero`:
  the Massey product contains zero exactly when some lift `β` has `β*u = 0`.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §2, Proposition 2.2 and Corollary 2.3.
* W. G. Dwyer, *Homology, Massey products and maps between groups*, J. Pure Appl. Algebra 6
  (1975), Theorem 2.4 (with the opposite sign convention for the value).
-/

public section

namespace TauCeti.ContCohomology

open UpperUnitriangularGroup _root_.groupCohomology

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
  {R : Type} [Ring R] [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R]
  [ContinuousSMul Γ R] {n : ℕ} [NeZero n]

/-- **The pulled-back corner class** `β*u ∈ H²(Γ, R)`: the pullback along a continuous
homomorphism `β : Γ → Uₙ₊₁(R) / Z`, `Z` the centre, of the class
`TauCeti.UpperUnitriangularGroup.cornerExtensionClass` of the corner extension. The class `u` is
read in the explicit `H²` of the discrete group `Uₙ₊₁(R) / Z` through
`TauCeti.ContCohomology.explicitH2AddEquivGroupCohomology`, and pulled back by
`TauCeti.ContCohomology.explicitMap2`. Continuity of `β` is openness of its kernel, and the action
of `Γ` on `R` is trivial (`htriv`). It is represented by the pullback of the corner factor set
(`TauCeti.ContCohomology.pullbackCornerExtensionClass_eq_H2pi`). -/
noncomputable def pullbackCornerExtensionClass (htriv : ∀ (g : Γ) (r : R), g • r = r)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (hβ : IsOpen (β.ker : Set Γ)) : H2 Γ R :=
  letI := DistribMulAction.compHom R (1 : upperUnitriangularGroup (Fin (n + 1)) R ⧸
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) →* AddMonoid.End R)
  letI := trivialMulDistribMulAction (upperUnitriangularGroup (Fin (n + 1)) R ⧸
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) (Multiplicative R)
  haveI : DiscreteTopology (upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  -- Both actions on the coefficients are trivial, so `ψ` and the identity are equivariant
  -- by definition.
  explicitMap2 _ R Γ R ⟨β, (β.isLocallyConstant_of_isOpen_ker hβ).continuous⟩ (AddMonoidHom.id R)
    continuous_id (fun g r ↦ (htriv g r).symm)
    ((explicitH2AddEquivGroupCohomology (MulEquiv.refl _) (AddEquiv.additiveMultiplicative R).symm
      (fun _ _ ↦ rfl)).symm cornerExtensionClass)

omit [ContinuousSMul Γ R] in
/-- The pullback of the corner factor set along a continuous homomorphism `β : Γ → Uₙ₊₁(R) / Z`,
`(g, h) ↦ ∑_{0 < m < n} β(g)₀ₘ β(h)_{mn}` on representatives, is a continuous `2`-cocycle. -/
theorem toAdd_cornerFactorSet_comp_mem_Z2 (htriv : ∀ (g : Γ) (r : R), g • r = r)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (hβ : IsOpen (β.ker : Set Γ)) :
    (fun x : Γ × Γ ↦ (cornerFactorSet (β x.1, β x.2)).toAdd) ∈ Z2 Γ R := by
  have hc : Continuous β := (β.isLocallyConstant_of_isOpen_ker hβ).continuous
  have : DiscreteTopology (upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  refine mem_Z2_iff.2 ⟨(continuous_of_discreteTopology (f := fun q ↦
    (cornerFactorSet (R := R) (n := n) q).toAdd)).comp
      ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)), ?_⟩
  -- The multiplicative cocycle identity of the factor set, read at `(β g, β h, β k)`.
  intro g h k
  let := trivialMulDistribMulAction (upperUnitriangularGroup (Fin (n + 1)) R ⧸
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) (Multiplicative R)
  have := congrArg Multiplicative.toAdd
    ((cornerFactorSet (R := R) (n := n)).isMulCocycle₂ (β g) (β h) (β k))
  simp only [toAdd_mul, trivialMulDistribMulAction_smul] at this
  simpa only [map_mul, htriv] using this

/-- **The pulled-back corner class is represented by the pulled-back factor set**: `β*u` is the
class of `(g, h) ↦ ∑_{0 < m < n} β(g)₀ₘ β(h)_{mn}`, the corner factor set
`TauCeti.UpperUnitriangularGroup.cornerFactorSet` read at `(β g, β h)`. -/
theorem pullbackCornerExtensionClass_eq_H2pi (htriv : ∀ (g : Γ) (r : R), g • r = r)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (hβ : IsOpen (β.ker : Set Γ)) :
    pullbackCornerExtensionClass htriv β hβ =
      H2pi Γ R ⟨_, toAdd_cornerFactorSet_comp_mem_Z2 htriv β hβ⟩ := by
  let := DistribMulAction.compHom R (1 : upperUnitriangularGroup (Fin (n + 1)) R ⧸
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) →* AddMonoid.End R)
  let := trivialMulDistribMulAction (upperUnitriangularGroup (Fin (n + 1)) R ⧸
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) (Multiplicative R)
  have : DiscreteTopology (upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  -- In the explicit `H²` of the discrete quotient, `u` is the class of the corner factor set.
  have hu : (explicitH2AddEquivGroupCohomology (MulEquiv.refl (upperUnitriangularGroup
      (Fin (n + 1)) R ⧸ Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)))
      (AddEquiv.additiveMultiplicative R).symm (fun _ _ ↦ rfl)).symm cornerExtensionClass =
      H2pi _ R ⟨_, toAdd_cornerFactorSet_comp_mem_Z2 (fun _ _ ↦ rfl)
        (MonoidHom.id (upperUnitriangularGroup (Fin (n + 1)) R ⧸
          Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))) (isOpen_discrete _)⟩ := by
    rw [AddEquiv.symm_apply_eq, cornerExtensionClass_def, FactorSet.cohomologyClass_def]
    exact (explicitH2AddEquivGroupCohomology_mk _ _ _ _
      (cornerFactorSet (R := R) (n := n)).toCocycles₂
      fun _ ↦ by rw [FactorSet.coe_toCocycles₂]; rfl).symm
  rw [pullbackCornerExtensionClass, hu]
  refine (explicitMap2_mk _ _ _ _ _ _ _ _ _).trans
    (congrArg (H2pi Γ R) (Subtype.ext (funext fun x ↦ ?_)))
  exact cocyclesMap2_apply _ _ _ _ _ _ _ _ _ x.1 x.2

omit [ContinuousSMul Γ R] in
/-- The value of a defining system is a continuous `2`-cocycle. -/
theorem DefiningSystem.value_mem_Z2 {χ : Fin n → Γ → R} (htriv : ∀ (g : Γ) (r : R), g • r = r)
    (D : DefiningSystem Γ R n χ) : D.value ∈ Z2 Γ R := by
  have hval : D.value = -fun x : Γ × Γ ↦
      (cornerFactorSet (D.toQuotientLift x.1, D.toQuotientLift x.2)).toAdd :=
    funext fun x ↦ D.value_eq_neg_toAdd_cornerFactorSet x.1 x.2
  rw [hval]
  exact neg_mem (toAdd_cornerFactorSet_comp_mem_Z2 htriv _ D.isOpen_ker_toQuotientLift)

/-- **The value of a defining system is minus the pulled-back corner class** (Harpaz–Wittenberg,
Proposition 2.2; Dwyer, Theorem 2.4, in the opposite sign convention). Let `R` be a discrete ring
with trivial action. The class in `H²(Γ, R)` of the value of a defining system `D` is `-β*u`, for
the homomorphism `β = D.toQuotientLift : Γ → Uₙ₊₁(R) / Z` attached to `D` by Dwyer's
correspondence and the class `u` of the corner extension. -/
theorem DefiningSystem.H2pi_value_eq_neg_pullbackCornerExtensionClass {χ : Fin n → Γ → R}
    (htriv : ∀ (g : Γ) (r : R), g • r = r) (D : DefiningSystem Γ R n χ) :
    H2pi Γ R ⟨D.value, D.value_mem_Z2 htriv⟩ =
      -pullbackCornerExtensionClass htriv D.toQuotientLift D.isOpen_ker_toQuotientLift := by
  rw [pullbackCornerExtensionClass_eq_H2pi, ← map_neg]
  exact congrArg (H2pi Γ R)
    (Subtype.ext (funext fun x ↦ D.value_eq_neg_toAdd_cornerFactorSet x.1 x.2))

/-- **Dwyer's criterion for containing zero, through the corner extension** (Harpaz–Wittenberg,
Corollary 2.3). Let `R` be a discrete ring with trivial action and `n ≥ 2`. The `n`-fold Massey
product of `χ` contains zero exactly when some continuous homomorphism `β : Γ → Uₙ₊₁(R) / Z` whose
adjacent entries are the `χ i` pulls the class of the corner extension back to zero. The
quantifier is over lifts: one lift can pull the class back to zero while another does not. -/
theorem masseyContainsZero_iff_exists_pullbackCornerExtensionClass_eq_zero
    (htriv : ∀ (g : Γ) (r : R), g • r = r) (hn : 2 ≤ n) (χ : Fin n → Γ → R) :
    MasseyContainsZero χ ↔
      ∃ β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
          Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R),
        ∃ hβ : IsOpen (β.ker : Set Γ),
          (∀ g : Γ, ∃ u : upperUnitriangularGroup (Fin (n + 1)) R,
            (QuotientGroup.mk u : upperUnitriangularGroup (Fin (n + 1)) R ⧸
                Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) = β g ∧
              ∀ i : Fin n, ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
                i.castSucc i.succ = χ i g) ∧
            pullbackCornerExtensionClass htriv β hβ = 0 := by
  -- A value is a continuous coboundary exactly when its class, `-β*u`, vanishes.
  have key : ∀ D : DefiningSystem Γ R n χ, (∃ f : Γ → R, Continuous f ∧
      ∀ g h : Γ, D.value (g, h) = f h - f (g * h) + f g) ↔
        pullbackCornerExtensionClass htriv D.toQuotientLift D.isOpen_ker_toQuotientLift = 0 :=
    fun D ↦ by
      rw [← neg_eq_zero, ← D.H2pi_value_eq_neg_pullbackCornerExtensionClass htriv]
      refine Iff.symm ((H2pi_eq_zero_iff (f := ⟨D.value, D.value_mem_Z2 htriv⟩)).trans
        mem_B2_iff' |>.trans ?_)
      simp only [htriv, eq_comm]
  rw [masseyContainsZero_iff]
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨_, (DefiningSystem.quotientLiftEquiv hn χ D).property.1,
    (DefiningSystem.quotientLiftEquiv hn χ D).property.2, ?_⟩, fun ⟨β, hβ, hχ, h0⟩ ↦
      ⟨DefiningSystem.ofQuotientLift hn β hβ hχ, (key _).2 ?_⟩⟩
  · simpa only [DefiningSystem.quotientLiftEquiv_apply_coe] using (key D).1 hD
  · simpa only [DefiningSystem.toQuotientLift_ofQuotientLift] using h0

end TauCeti.ContCohomology
