/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.InvariantsAction
public import TauCeti.RepresentationTheory.Coinduced.Invariants
public import TauCeti.RepresentationTheory.LevelForms.LeftHecke

/-!
# Gross's rational model of level forms

Let `G` be a group, `Γ` and `J` subgroups of `G`, and `π` a representation of `G` on a module `M`
over a commutative ring. Algebraic modular forms admit two models.

* **Gross's rational model.** The functions `F : G → M` with `F (γ * g) = π γ (F g)` for `γ ∈ Γ`
  and `F (g * u) = F g` for `u ∈ J`. These are the `J`-invariant vectors of the representation of
  `G` coinduced from the restriction of `π` to `Γ`,
  `invariants ((coind Γ.subtype (π.comp Γ.subtype)).comp J.subtype)`
  (`Representation.mem_invariants_coind_comp_subtype_iff`).
* **The level covariance model.** The level forms `Representation.levelForms ρ Γ`: the functions
  `f : G → M` with `f (γ * g) = f g` for `γ ∈ Γ` and `f (g * u) = π(u⁻¹) (f g)` for `u ∈ J`, the
  right action `m ∣ u = π(u⁻¹) m` of `J` being encoded as a representation `ρ` of `Jᵐᵒᵖ`.

When the coefficient representation of the rational points is the restriction of a
representation of the whole group, as for an algebraic representation evaluated at the `p`-adic
components of finite adelic points, the two models agree: `f g = π(g⁻¹) (F g)`, with inverse
`F g = π g (f g)` (`Representation.invariantsCoindEquivLevelForms`). The change of values uses only
the action law of `π`, with no finiteness of class sets or stabilizers.

The equivalence carries Gross's Hecke operators to the weighted ones. If `(J, S)` is a Hecke pair
and `J g J = ⊔ᵢ gᵢ J`, the double coset acts on the rational model by the unweighted sum
`F ↦ (x ↦ ∑ᵢ F (x * gᵢ))`, which is `HeckeCoset.invariantsHecke` for the coinduced representation,
and on the level forms by the weighted sum `f ↦ (x ↦ ∑ᵢ π(gᵢ) (f (x * gᵢ)))`
(`Representation.levelFormsLeftHecke`). Since `π(gᵢ) π((x * gᵢ)⁻¹) = π(x⁻¹)`, the equivalence
intertwines them
(`Representation.invariantsCoindEquivLevelForms_invariantsHecke`), and so it intertwines the
actions of the whole Hecke ring (`Representation.invariantsCoindEquivLevelForms_invariantsAction`).

## Main definitions

* `Representation.invariantsCoindEquivLevelForms π hρ`: the linear equivalence
  `F ↦ (g ↦ π(g⁻¹) (F g))` from Gross's rational model onto the level forms.

## Main results

* `Representation.inv_apply_mem_levelForms_iff`: `g ↦ π(g⁻¹) (F g)` is a level form exactly when
  `F` satisfies Gross's covariance laws; this needs only a commutative semiring.
* `Representation.invariantsCoindEquivLevelForms_invariantsHecke`: the equivalence carries the
  unweighted Hecke operator of a double coset to the weighted one.
* `Representation.invariantsCoindEquivLevelForms_invariantsAction`: the same for every element of
  the Hecke ring.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6, for the rational
  model `F (γ g k) = ρ(γ) F(g)` and its Hecke operators.
* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  §5.7.2, for the level covariant spaces `S(U, A)`, `f (g u) = u⁻¹ f(g)`, and the change of
  values between the two models.
-/

public section

open DoubleCoset MulOpposite

open scoped HeckeCosetModule Pointwise

namespace Representation

variable {G : Type*} [Group G] {Γ J : Subgroup G}

section Iff

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {π : Representation R G M} {ρ : Representation R Jᵐᵒᵖ M}

/-- **Gross's covariance laws as level covariance.** Let the right action `ρ` of the level `J` be
`m ∣ u = π(u⁻¹) m`. Then `g ↦ π(g⁻¹) (F g)` is a level form exactly when `F (γ * g) = π γ (F g)`
for `γ ∈ Γ` and `F (g * u) = F g` for `u ∈ J`. -/
theorem inv_apply_mem_levelForms_iff (hρ : ∀ u : J, ρ (op u) = π (u : G)⁻¹) {F : G → M} :
    (fun g ↦ π g⁻¹ (F g)) ∈ ρ.levelForms Γ ↔
      (∀ γ ∈ Γ, ∀ g, F (γ * g) = π γ (F g)) ∧ ∀ u ∈ J, ∀ g, F (g * u) = F g := by
  simp only [mem_levelForms_iff, hρ]
  refine ⟨fun ⟨hΓ, hJ⟩ ↦ ⟨fun γ hγ g ↦ ?_, fun u hu g ↦ ?_⟩,
    fun ⟨hΓ, hJ⟩ ↦ ⟨fun γ hγ g ↦ ?_, fun u g ↦ ?_⟩⟩
  · have h := congrArg (π (γ * g)) (hΓ γ hγ g)
    rwa [self_inv_apply, map_mul, mul_apply_eq_comp, self_inv_apply] at h
  · have h := congrArg (π (g * u)) (hJ ⟨u, hu⟩ g)
    rwa [self_inv_apply, map_mul, mul_apply_eq_comp, self_inv_apply, self_inv_apply] at h
  · rw [hΓ γ hγ g, mul_inv_rev, map_mul, mul_apply_eq_comp, inv_self_apply]
  · rw [hJ u u.property g, mul_inv_rev, map_mul, mul_apply_eq_comp]

end Iff

section Equiv

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {π : Representation R G M} {ρ : Representation R Jᵐᵒᵖ M}

variable (π) in
/-- **Gross's rational model is the level covariance model.** Let the right action `ρ` of the
level `J` be `m ∣ u = π(u⁻¹) m`. The `J`-invariant functions `F` coinduced from the restriction of
`π` to `Γ`, that is `F (γ * g * u) = π γ (F g)` for `γ ∈ Γ` and `u ∈ J`, correspond to the level
forms of `ρ` by `F ↦ (g ↦ π(g⁻¹) (F g))`, with inverse `f ↦ (g ↦ π g (f g))`. -/
noncomputable def invariantsCoindEquivLevelForms (hρ : ∀ u : J, ρ (op u) = π (u : G)⁻¹) :
    invariants ((coind Γ.subtype (π.comp Γ.subtype)).comp J.subtype) ≃ₗ[R] ρ.levelForms Γ where
  toFun F := ⟨fun g ↦ π g⁻¹ ((F : coindV Γ.subtype (π.comp Γ.subtype)) g),
    (inv_apply_mem_levelForms_iff hρ).2
      ⟨fun γ hγ g ↦ (F : coindV Γ.subtype (π.comp Γ.subtype)).property ⟨γ, hγ⟩ g,
        fun u hu g ↦ mem_invariants_coind_comp_subtype_iff _ |>.1 F.property g u hu⟩⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun f :=
    have hf : (fun g ↦ π g⁻¹ (π g ((f : G → M) g))) ∈ ρ.levelForms Γ := by
      simpa only [inv_self_apply] using f.property
    ⟨⟨fun g ↦ π g ((f : G → M) g),
        fun γ g ↦ ((inv_apply_mem_levelForms_iff hρ).1 hf).1 γ γ.property g⟩,
      mem_invariants_coind_comp_subtype_iff _ |>.2 fun g u hu ↦
        ((inv_apply_mem_levelForms_iff hρ).1 hf).2 u hu g⟩
  left_inv F := by ext; simp
  right_inv f := by ext; simp

variable (hρ : ∀ u : J, ρ (op u) = π (u : G)⁻¹)

/-- The equivalence twists the values of `F` by `π(g⁻¹)`. -/
@[simp]
theorem coe_invariantsCoindEquivLevelForms_apply
    (F : invariants ((coind Γ.subtype (π.comp Γ.subtype)).comp J.subtype)) (g : G) :
    (invariantsCoindEquivLevelForms π hρ F : G → M) g =
      π g⁻¹ ((F : coindV Γ.subtype (π.comp Γ.subtype)) g) :=
  (rfl)

/-- The inverse equivalence untwists the values of a level form `f` by `π g`. -/
@[simp]
theorem coe_invariantsCoindEquivLevelForms_symm_apply (f : ρ.levelForms Γ) (g : G) :
    ((((invariantsCoindEquivLevelForms π hρ).symm f :
      invariants ((coind Γ.subtype (π.comp Γ.subtype)).comp J.subtype)) :
        coindV Γ.subtype (π.comp Γ.subtype)) : G → M) g = π g ((f : G → M) g) :=
  (rfl)

end Equiv

section Hecke

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (π : Representation R G M) (Γ : Subgroup G) {S : Submonoid G} [IsHeckeTriple S J J]

/-- **Gross's Hecke operators are the weighted Hecke operators.** For a Hecke pair `(J, S)`, the
equivalence between Gross's rational model and the level forms of `m ∣ u = π(u⁻¹) m` carries the
unweighted Hecke operator `F ↦ (x ↦ ∑ᵢ F (x * gᵢ))` of a double coset `J g J = ⊔ᵢ gᵢ J` to the
weighted Hecke operator `f ↦ (x ↦ ∑ᵢ π(gᵢ) (f (x * gᵢ)))`. -/
theorem invariantsCoindEquivLevelForms_invariantsHecke (D : HeckeCoset S J J)
    (F : invariants ((coind Γ.subtype (π.comp Γ.subtype)).comp J.subtype)) :
    invariantsCoindEquivLevelForms π
        (restrictLevel_inverseAction_comp_subtype_apply_op (IsHeckeTriple.left_le (H₁ := J) J))
        (D.invariantsHecke (coind Γ.subtype (π.comp Γ.subtype)) F) =
      levelFormsLeftHecke (π.comp S.subtype) Γ D
        (invariantsCoindEquivLevelForms π
          (restrictLevel_inverseAction_comp_subtype_apply_op (IsHeckeTriple.left_le (H₁ := J) J))
          F) := by
  have hb := Subgroup.isCosetSystem_out_mul J J (D.rep : G)
  let b : DecompQuotient J J (D.rep : G) → S := fun i ↦
    ⟨(i.out : G) * D.rep, S.mul_mem (IsHeckeTriple.left_le J i.out.property) D.rep.property⟩
  ext x
  rw [coe_levelFormsLeftHecke_apply_eq_sum_of_isCosetSystem _ Γ D b hb,
    coe_invariantsCoindEquivLevelForms_apply,
    D.invariantsHecke_eq_sum_of_isCosetSystem _ hb, Submodule.coe_sum, Finset.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_invariantsCoindEquivLevelForms_apply, MonoidHom.comp_apply, Submonoid.coe_subtype,
    ← mul_apply_eq_comp, ← map_mul, mul_inv_rev, mul_inv_cancel_left, coe_coind_apply]

/-- **Gross's Hecke action is the weighted Hecke action.** For a Hecke pair `(J, S)`, the
equivalence between Gross's rational model and the level forms of `m ∣ u = π(u⁻¹) m` intertwines
the action of the Hecke ring `𝕋 S J R` on the `J`-invariants of the coinduced representation with
its action on the level forms by weighted Hecke operators. -/
theorem invariantsCoindEquivLevelForms_invariantsAction (f : 𝕋 S J R)
    (F : invariants ((coind Γ.subtype (π.comp Γ.subtype)).comp J.subtype)) :
    invariantsCoindEquivLevelForms π
        (restrictLevel_inverseAction_comp_subtype_apply_op (IsHeckeTriple.left_le (H₁ := J) J))
        (HeckeCosetModule.invariantsAction (coind Γ.subtype (π.comp Γ.subtype)) f F) =
      levelFormsLeftHeckeAction (π.comp S.subtype) Γ f
        (invariantsCoindEquivLevelForms π
          (restrictLevel_inverseAction_comp_subtype_apply_op (IsHeckeTriple.left_le (H₁ := J) J))
          F) := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
      h₁, h₂]
  | hsingle D c => rw [HeckeCosetModule.invariantsAction_single, levelFormsLeftHeckeAction_single,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      invariantsCoindEquivLevelForms_invariantsHecke]

end Hecke

end Representation
