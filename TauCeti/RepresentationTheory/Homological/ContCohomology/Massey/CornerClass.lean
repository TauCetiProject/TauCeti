/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Massey.Dwyer
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Defect
import TauCeti.Topology.Algebra.Group.DiscreteCoordinates
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.Quotient.Basic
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
* `TauCeti.ContCohomology.exists_lift_of_pullbackCornerExtensionClass_eq_zero`: lifting a
  continuous homomorphism `β : Γ → U/Z` to `Γ → U` when its corner class `β*u` vanishes.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §2, Proposition 2.2 and Corollary 2.3.
* W. G. Dwyer, *Homology, Massey products and maps between groups*, J. Pure Appl. Algebra 6
  (1975), Theorem 2.4 (with the opposite sign convention for the value).
-/

public section

namespace TauCeti.ContCohomology

open UpperUnitriangularGroup _root_.groupCohomology

/-! ### The discrete quotient `Uₙ₊₁(R) / Z` with trivial coefficients -/

variable {R : Type} [Ring R] {n : ℕ}

/-- The trivial action of `Uₙ₊₁(R) / Z` on `Multiplicative R`, the coefficients of the corner
extension class in Mathlib's group cohomology. -/
private local instance quotientCenterMulDistribMulAction :
    MulDistribMulAction (upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) (Multiplicative R) :=
  trivialMulDistribMulAction _ _

/-- The trivial action of `Uₙ₊₁(R) / Z` on `R`, the coefficients of the corner extension class. -/
private local instance quotientCenterDistribMulAction :
    DistribMulAction (upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) R :=
  DistribMulAction.compHom R (1 : upperUnitriangularGroup (Fin (n + 1)) R ⧸
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) →* AddMonoid.End R)

/-- `Uₙ₊₁(R) / Z` acts trivially on `R`: `1 : Uₙ₊₁(R) / Z →* AddMonoid.End R` is the identity
everywhere. -/
private theorem quotientCenter_smul (q : upperUnitriangularGroup (Fin (n + 1)) R ⧸
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) (r : R) : q • r = r :=
  congrArg (fun f : AddMonoid.End R ↦ f r) (one_apply (F := _ →* AddMonoid.End R) q)

/-- `(AddEquiv.additiveMultiplicative R).symm` intertwines the two trivial actions of
`Uₙ₊₁(R) / Z`, on `R` and on the representation `Additive (Multiplicative R)`. -/
private theorem additiveMultiplicative_symm_quotientCenter_smul
    (q : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) (r : R) :
    (AddEquiv.additiveMultiplicative R).symm (q • r) =
      (Rep.ofMulDistribMulAction _ (Multiplicative R)).ρ (MulEquiv.refl _ q)
        ((AddEquiv.additiveMultiplicative R).symm r) := by
  rw [quotientCenter_smul, Rep.ofMulDistribMulAction_ρ_apply_apply,
    trivialMulDistribMulAction_smul]
  simp

section CentralCorrection

variable {Γ : Type*} [Monoid Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
  [TopologicalSpace R] [IsTopologicalAddGroup R] [DistribMulAction Γ R] [ContinuousSMul Γ R]
  [NeZero n]

/-- Turn a vanishing central obstruction `H2pi Γ R f = 0` for `b : Γ → Uₙ₊₁(R)` into a
multiplicative central correction `g ↦ cornerHom (ofAdd (a g)) * b g` with continuous `a : Γ → R`,
via `TauCeti.NonabelianH1.H2pi_eq_zero_iff_exists_central_mul_isCocycle`. -/
theorem exists_central_mul_hom_of_H2pi_eq_zero (htriv : ∀ (g : Γ) (r : R), g • r = r)
    {b : Γ → upperUnitriangularGroup (Fin (n + 1)) R} {f : Z2 Γ R}
    (hf : ∀ g h : Γ,
      cornerHom (Multiplicative.ofAdd (f.val (g, h))) = b g * b h * (b (g * h))⁻¹)
    (h0 : H2pi Γ R f = 0) :
    ∃ (a : Γ → R) (ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) R),
      Continuous a ∧ ∀ g : Γ, ρ' g = cornerHom (Multiplicative.ofAdd (a g)) * b g := by
  let _ : MulDistribMulAction Γ (upperUnitriangularGroup (Fin (n + 1)) R) :=
    MulDistribMulAction.compHom (upperUnitriangularGroup (Fin (n + 1)) R)
      (1 : Γ →* MulAut (upperUnitriangularGroup (Fin (n + 1)) R))
  have htrivU (g : Γ) (u : upperUnitriangularGroup (Fin (n + 1)) R) : g • u = u := by
    change (1 : Γ →* MulAut (upperUnitriangularGroup (Fin (n + 1)) R)) g u = u
    simp only [one_apply, MulAut.one_apply]
  have hequiv : ∀ (g : Γ) (m : Multiplicative R),
      cornerHom (n := n) (g • m) = g • cornerHom (n := n) m := fun g m ↦ by
    have hsm : g • m = m := Multiplicative.toAdd.injective (htriv g m.toAdd)
    rw [hsm, htrivU]
  have hcent : (cornerHom (R := R) (n := n)).range ≤
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) := by
    rintro _ ⟨t, rfl⟩; exact cornerHom_mem_center t
  obtain ⟨a, ha_cont, hmul⟩ :=
    (NonabelianH1.H2pi_eq_zero_iff_exists_central_mul_isCocycle (G := Γ) (M := R)
      (B := upperUnitriangularGroup (Fin (n + 1)) R) (i := cornerHom (R := R) (n := n))
      cornerHom_injective hequiv hcent (b := b)
      (fun ⟨g, h⟩ ↦ by rw [NonabelianH1.defect_apply, htrivU]; exact hf g h)).1 h0
  exact ⟨a, MonoidHom.mk' (fun g ↦ cornerHom (Multiplicative.ofAdd (a g)) * b g)
    (fun g h ↦ by simpa only [htrivU] using hmul g h), ha_cont, fun _ ↦ rfl⟩

end CentralCorrection

variable [TopologicalSpace R] [DiscreteTopology R]

/-- The corner factor set `TauCeti.UpperUnitriangularGroup.cornerFactorSet`, read additively, is a
continuous `2`-cocycle of the discrete group `Uₙ₊₁(R) / Z`. -/
private theorem toAdd_cornerFactorSet_mem_Z2 [NeZero n] :
    (fun q ↦ (cornerFactorSet (R := R) (n := n) q).toAdd) ∈
      Z2 (upperUnitriangularGroup (Fin (n + 1)) R ⧸
        Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) R := by
  refine mem_Z2_iff.2 ⟨continuous_of_discreteTopology, fun g h k ↦ ?_⟩
  -- The multiplicative cocycle identity of the factor set, read additively.
  have := congrArg Multiplicative.toAdd ((cornerFactorSet (R := R) (n := n)).isMulCocycle₂ g h k)
  simp only [toAdd_mul, trivialMulDistribMulAction_smul] at this
  simpa only [quotientCenter_smul] using this

/-! ### The pulled-back corner class -/

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ] [DistribMulAction Γ R]
  [ContinuousSMul Γ R] [NeZero n]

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
  explicitMap2 _ R Γ R ⟨β, (β.isLocallyConstant_of_isOpen_ker hβ).continuous⟩ (AddMonoidHom.id R)
    continuous_id
    (fun g r ↦ by rw [AddMonoidHom.id_apply, AddMonoidHom.id_apply, quotientCenter_smul, htriv])
    ((explicitH2AddEquivGroupCohomology (MulEquiv.refl _) (AddEquiv.additiveMultiplicative R).symm
      additiveMultiplicative_symm_quotientCenter_smul).symm cornerExtensionClass)

omit [ContinuousMul Γ] [ContinuousSMul Γ R] in
/-- The pullback of the corner factor set along a continuous homomorphism `β : Γ → Uₙ₊₁(R) / Z`,
`(g, h) ↦ ∑_{0 < m < n} β(g)₀ₘ β(h)_{mn}` on representatives, is a continuous `2`-cocycle. -/
theorem toAdd_cornerFactorSet_comp_mem_Z2 [SeparatelyContinuousMul Γ]
    (htriv : ∀ (g : Γ) (r : R), g • r = r)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (hβ : IsOpen (β.ker : Set Γ)) :
    (fun x : Γ × Γ ↦ (cornerFactorSet (β x.1, β x.2)).toAdd) ∈ Z2 Γ R := by
  -- The pullback of the cocycle of the discrete quotient along the compatible pair `(β, id)`.
  have := cochainsMap2_mem_Z2 _ R Γ R ⟨β, (β.isLocallyConstant_of_isOpen_ker hβ).continuous⟩
    (AddMonoidHom.id R) continuous_id
    (fun g r ↦ by rw [AddMonoidHom.id_apply, AddMonoidHom.id_apply, quotientCenter_smul, htriv])
    toAdd_cornerFactorSet_mem_Z2
  -- The pulled-back cochain, read pointwise.
  convert this using 1
  ext ⟨g, h⟩
  simp only [cochainsMap2_apply, AddMonoidHom.id_apply]
  -- The bundled `⟨β, _⟩ : Γ →ₜ* Uₙ₊₁(R) / Z` coerces to `β` by definition.
  rfl

/-- **The pulled-back corner class is represented by the pulled-back factor set**: `β*u` is the
class of `(g, h) ↦ ∑_{0 < m < n} β(g)₀ₘ β(h)_{mn}`, the corner factor set
`TauCeti.UpperUnitriangularGroup.cornerFactorSet` read at `(β g, β h)`. -/
theorem pullbackCornerExtensionClass_eq_H2pi (htriv : ∀ (g : Γ) (r : R), g • r = r)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (hβ : IsOpen (β.ker : Set Γ)) :
    pullbackCornerExtensionClass htriv β hβ =
      H2pi Γ R ⟨_, toAdd_cornerFactorSet_comp_mem_Z2 htriv β hβ⟩ := by
  -- In the explicit `H²` of the discrete quotient, `u` is the class of the corner factor set.
  have hu : (explicitH2AddEquivGroupCohomology (MulEquiv.refl (upperUnitriangularGroup
      (Fin (n + 1)) R ⧸ Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)))
      (AddEquiv.additiveMultiplicative R).symm
      additiveMultiplicative_symm_quotientCenter_smul).symm cornerExtensionClass =
      H2pi _ R ⟨_, toAdd_cornerFactorSet_mem_Z2⟩ := by
    rw [AddEquiv.symm_apply_eq, cornerExtensionClass_def, FactorSet.cohomologyClass_def]
    refine (explicitH2AddEquivGroupCohomology_mk _ _ _ _
      (cornerFactorSet (R := R) (n := n)).toCocycles₂ fun _ ↦ ?_).symm
    rw [FactorSet.coe_toCocycles₂, MulEquiv.refl_symm, MulEquiv.refl_apply, MulEquiv.refl_apply,
      Prod.mk.eta]
    -- Both sides are the factor set at `q`: `(AddEquiv.additiveMultiplicative R).symm ∘ toAdd` is
    -- `Additive.ofMul` by definition, and the carrier of `Rep.ofMulDistribMulAction` is
    -- `Additive (Multiplicative R)` only up to unfolding, so the rewriting API does not apply.
    rfl
  rw [pullbackCornerExtensionClass, hu]
  refine (explicitMap2_mk _ _ _ _ _ _ _ _ _).trans (congrArg (H2pi Γ R) (Subtype.ext ?_))
  ext ⟨g, h⟩
  rw [cocyclesMap2_apply, AddMonoidHom.id_apply]
  -- Both sides are the factor set at `(β g, β h)`: the bundled `⟨β, _⟩ : Γ →ₜ* Uₙ₊₁(R) / Z`
  -- coerces to `β` by definition.
  rfl

omit [ContinuousMul Γ] [ContinuousSMul Γ R] in
/-- The value of a defining system is a continuous `2`-cocycle. -/
theorem DefiningSystem.value_mem_Z2 [SeparatelyContinuousMul Γ] {χ : Fin n → Γ → R}
    (htriv : ∀ (g : Γ) (r : R), g • r = r) (D : DefiningSystem Γ R n χ) : D.value ∈ Z2 Γ R := by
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

/-- **A homomorphism to `U/Z` with vanishing corner class lifts to `U`.** If `β*u = 0` in
`H²(Γ, R)` (trivial action), then there exists a continuous homomorphism `ρ' : Γ → U` lifting
`β`. -/
theorem exists_lift_of_pullbackCornerExtensionClass_eq_zero
    (htriv : ∀ (g : Γ) (r : R), g • r = r)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (hβ : IsOpen (β.ker : Set Γ))
    (h0 : pullbackCornerExtensionClass htriv β hβ = 0) :
    ∃ ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) R,
      IsOpen (ρ'.ker : Set Γ) ∧ (QuotientGroup.mk' _).comp ρ' = β := by
  rw [pullbackCornerExtensionClass_eq_H2pi] at h0
  have hdef (g h : Γ) :
      cornerHom (Multiplicative.ofAdd (cornerFactorSet (β g, β h)).toAdd) =
        cornerSection (β g) * cornerSection (β h) * (cornerSection (β (g * h)))⁻¹ := by
    rw [ofAdd_toAdd, cornerHom_cornerFactorSet, β.map_mul]
  obtain ⟨a, ρ', ha_cont, hρ'⟩ := exists_central_mul_hom_of_H2pi_eq_zero htriv hdef h0
  have hρ'open : IsOpen (ρ'.ker : Set Γ) :=
    ρ'.isOpen_ker_of_discrete_coordinate ha_cont hβ (one_mem _) fun g hg hag ↦ by
      rw [hρ' g, hρ' 1, hag, MonoidHom.mem_ker.1 hg, β.map_one]
  refine ⟨ρ', hρ'open, MonoidHom.ext fun g ↦ ?_⟩
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, hρ']
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (cornerHom_mem_center _), one_mul,
    mk_cornerSection]

end TauCeti.ContCohomology
