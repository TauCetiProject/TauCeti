/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.Pointwise
public import TauCeti.NumberTheory.HeckeRing.Inversion
public import TauCeti.RepresentationTheory.LevelForms.Hecke
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic

/-!
# Weighted Hecke operators on level forms

Let `G` be a group, `Γ` and `J` subgroups of `G`, and `S` a submonoid of `G` containing `J` such
that `(J, S)` is a Hecke pair (`IsHeckeTriple S J J`). Let `σ` be a *left* action of `S` on a
module `M`. The level forms of `σ` are the functions `f : G → M` with
`f (γ * g * u) = σ(u⁻¹) (f g)` for `γ ∈ Γ` and `u ∈ J`, as for the spaces of algebraic modular
forms `S(J, M) = {f | f (γ g u) = u⁻¹ f(g)}`. For a decomposition `J g J = ⊔ᵢ gᵢ J` into
left cosets, the Hecke operator of the double coset is the weighted sum

`[J g J] f (x) = ∑ᵢ σ(gᵢ) (f (x * gᵢ))`.

A bare action of `J` does not define `σ(gᵢ)` for `gᵢ ∉ J`; this is why `σ` is an action of the
whole monoid `S`.

This file obtains these operators from the slash operators of
`TauCeti.RepresentationTheory.LevelForms.Hecke` by inversion. On the inverse submonoid `S⁻¹` the
rule `m ∣ δ = σ(δ⁻¹) m` is a right action (`Representation.inverseAction`), whose restriction to
`J` is `u ↦ σ(u⁻¹)`, so the level forms of `σ` are those of this right action. Inverting the
decomposition gives `J g⁻¹ J = ⊔ᵢ J gᵢ⁻¹`, and the slash operator of `gᵢ⁻¹` is
`(f ∣ gᵢ⁻¹) x = σ(gᵢ) (f (x * gᵢ))`. Hence the weighted sum is the slash Hecke operator
`T_{g⁻¹}` (`Representation.levelFormsLeftHecke`), it does not depend on the representatives `gᵢ`
(`Representation.coe_levelFormsLeftHecke_apply_eq_sum_of_isCosetSystem`), and it preserves the
level forms. Inversion is an anti-isomorphism `𝕋 S J R ≃ₐ[R] (𝕋 S⁻¹ J R)ᵐᵒᵖ`
(`HeckeCosetModule.invAlgEquiv`), and the slash Hecke operators are an action of the opposite
ring `(𝕋 S⁻¹ J R)ᵐᵒᵖ`. Composing the two, the weighted sums are an action of the Hecke ring
`𝕋 S J R` itself, with its structure constants: `[D₁] ∘ [D₂]` is the operator of `[D₁] * [D₂]`
(`Representation.levelFormsLeftHecke_comp`, `Representation.levelFormsLeftHeckeAction`).

## Main definitions

* `Representation.inverseAction σ`: the right action `m ∣ δ = σ(δ⁻¹) m` of `S⁻¹`.
* `Representation.levelFormsLeftHecke σ Γ D`: the weighted Hecke operator of a double coset `D`.
* `Representation.levelFormsLeftHeckeAction σ Γ`: the action of the Hecke ring `𝕋 S J R` on the
  level forms of `σ`.

## Main results

* `Representation.mem_levelForms_restrictLevel_inverseAction_iff`: the level forms of `σ` are the
  functions with `f (γ * g * u) = σ(u⁻¹) (f g)`.
* `Representation.coe_levelFormsLeftHecke_apply_eq_sum_of_isCosetSystem`: for any decomposition
  `J g J = ⊔ᵢ gᵢ J`, `[J g J] f (x) = ∑ᵢ σ(gᵢ) (f (x * gᵢ))`.
* `Representation.levelFormsLeftHecke_one`: the identity double coset acts as the identity.
* `Representation.levelFormsLeftHecke_comp`: `[D₁] ∘ [D₂]` is the operator of `[D₁] * [D₂]`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.4, for Hecke operators as weighted coset sums.
* B. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §6, for Hecke operators on
  algebraic modular forms.
* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  §5.7.2, for the operators `[J g J] f (x) = ∑ᵢ gᵢ f (x gᵢ)` on the spaces `S(U, A)`.
-/

public section

open DoubleCoset MulOpposite

open scoped HeckeCosetModule Pointwise

namespace Representation

variable {G : Type*} [Group G] {S : Submonoid G} {J : Subgroup G}

section InverseAction

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (σ : Representation R S M)

/-- **The inverse action.** A left action `σ` of a submonoid `S` of a group, read as the right
action `m ∣ δ = σ(δ⁻¹) m` of the inverse submonoid `S⁻¹`: a representation of `(S⁻¹)ᵐᵒᵖ`. -/
def inverseAction : Representation R (↥(S⁻¹))ᵐᵒᵖ M :=
  σ.comp S.mulEquivInvMop.symm.toMonoidHom

/-- The inverse action of `δ ∈ S⁻¹` is the action of `δ⁻¹ ∈ S`. -/
@[simp]
theorem inverseAction_apply (δ : (↥(S⁻¹))ᵐᵒᵖ) :
    inverseAction σ δ = σ ⟨((unop δ : ↥(S⁻¹)) : G)⁻¹, Submonoid.mem_inv.mp (unop δ).property⟩ := by
  rw [inverseAction, MonoidHom.comp_apply]
  congr 1
  ext
  simp

/-- **Level forms of a left action.** A function is a level form for the inverse action of `σ`
exactly when `f (γ * g * u) = σ(u⁻¹) (f g)` for all `γ ∈ Γ`, `g ∈ G` and `u ∈ J`. -/
theorem mem_levelForms_restrictLevel_inverseAction_iff (hJ : J.toSubmonoid ≤ S⁻¹)
    (Γ : Subgroup G) {f : G → M} :
    f ∈ levelForms (restrictLevel (inverseAction σ) hJ) Γ ↔
      ∀ γ ∈ Γ, ∀ g, ∀ u : J,
        f (γ * g * u) = σ ⟨(u : G)⁻¹, Submonoid.mem_inv.mp (hJ u.property)⟩ (f g) := by
  rw [mem_levelForms_iff]
  refine ⟨fun ⟨hΓ, hJf⟩ γ hγ g u ↦ ?_, fun h ↦ ⟨fun γ hγ g ↦ ?_, fun u g ↦ ?_⟩⟩
  · rw [hJf u, hΓ γ hγ]
    simp
  · simpa [← Submonoid.one_def] using h γ hγ g 1
  · simpa using h 1 Γ.one_mem g u

/-- For the restriction to `S` of a representation `π` of the whole group, the right action of
`u ∈ J` obtained from the inverse action is `π(u⁻¹)`. -/
theorem restrictLevel_inverseAction_comp_subtype_apply_op {π : Representation R G M}
    (hJ : J.toSubmonoid ≤ S⁻¹) (u : J) :
    restrictLevel (inverseAction (π.comp S.subtype)) hJ (op u) = π (u : G)⁻¹ := by
  simp

end InverseAction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (σ : Representation R S M) [IsHeckeTriple S J J] (Γ : Subgroup G)

/-- **The weighted Hecke operator of a double coset** `D = J g J` of the Hecke pair `(J, S)` on
the level forms of a left action `σ` of `S`: the slash Hecke operator of the inverted double
coset `J g⁻¹ J` for the inverse action. For any decomposition `J g J = ⊔ᵢ gᵢ J` it is
`f ↦ (x ↦ ∑ᵢ σ(gᵢ) (f (x * gᵢ)))`
(`Representation.coe_levelFormsLeftHecke_apply_eq_sum_of_isCosetSystem`). -/
noncomputable def levelFormsLeftHecke (D : HeckeCoset S J J) :
    levelForms (restrictLevel (inverseAction σ) (IsHeckeTriple.left_le (H₁ := J) J)) Γ →ₗ[R]
      levelForms (restrictLevel (inverseAction σ) (IsHeckeTriple.left_le (H₁ := J) J)) Γ :=
  levelFormsHecke (inverseAction σ) Γ (HeckeCoset.invEquiv D)

/-- The weighted Hecke operator of `D` is the slash Hecke operator of the inverted double coset. -/
theorem levelFormsLeftHecke_def (D : HeckeCoset S J J) :
    levelFormsLeftHecke σ Γ D = levelFormsHecke (inverseAction σ) Γ (HeckeCoset.invEquiv D) :=
  (rfl)

/-- **The weighted coset sum, independently of the representatives.** If the left cosets
`gᵢ J`, `gᵢ ∈ S`, decompose the double coset `D = J g J`, then the Hecke operator of `D` sends a
level form `f` to `x ↦ ∑ᵢ σ(gᵢ) (f (x * gᵢ))`. -/
theorem coe_levelFormsLeftHecke_apply_eq_sum_of_isCosetSystem (D : HeckeCoset S J J)
    {ι : Type*} [Fintype ι] (g : ι → S) (hg : J.IsCosetSystem J (D.rep : G) fun i ↦ (g i : G))
    (f : levelForms (restrictLevel (inverseAction σ) (IsHeckeTriple.left_le (H₁ := J) J)) Γ)
    (x : G) :
    (levelFormsLeftHecke σ Γ D f : G → M) x = ∑ i, σ (g i) ((f : G → M) (x * g i)) := by
  have hcover : doubleCoset ((HeckeCoset.invEquiv D).rep : G) J J =
      ⋃ i, op ((unop (S.mulEquivInvMop (g i)) : ↥(S⁻¹)) : G) • (J : Set G) := by
    rw [doubleCoset_eq_of_mem (HeckeCoset.rep_invEquiv_mem_doubleCoset D)]
    simpa using hg.doubleCoset_inv_eq_iUnion_op_inv_smul
  have hinj : Function.Injective fun i ↦
      op ((unop (S.mulEquivInvMop (g i)) : ↥(S⁻¹)) : G) • (J : Set G) := by
    simpa using hg.injective_op_inv_smul
  rw [levelFormsLeftHecke_def, coe_levelFormsHecke_eq_sum_of_rightCosets _ Γ _
    (fun i ↦ unop (S.mulEquivInvMop (g i))) hcover hinj, Finset.sum_apply]
  simp

/-- **The identity double coset acts as the identity.** -/
@[simp]
theorem levelFormsLeftHecke_one :
    levelFormsLeftHecke σ Γ (1 : HeckeCoset S J J) = LinearMap.id := by
  rw [levelFormsLeftHecke_def, HeckeCoset.invEquiv_one, levelFormsHecke_one]

/-- **The Hecke ring acts on the level forms of a left action.** For a Hecke pair `(J, S)` and a
left action `σ` of `S` on `M`, the element `∑_D c_D [D]` of `𝕋 S J R` acts on the level forms of
`σ` by `∑_D c_D [D]`, where `[D]` is the weighted Hecke operator
`Representation.levelFormsLeftHecke`. It is the action of the opposite Hecke ring of `S⁻¹` on the
level forms of the inverse action, composed with the inversion anti-isomorphism
`HeckeCosetModule.invAlgEquiv`; so, unlike the slash Hecke operators, it is an `R`-algebra
homomorphism from the Hecke ring itself. -/
noncomputable def levelFormsLeftHeckeAction :
    𝕋 S J R →ₐ[R]
      Module.End R
        (levelForms (restrictLevel (inverseAction σ) (IsHeckeTriple.left_le (H₁ := J) J)) Γ) :=
  (levelFormsHeckeAction (inverseAction σ) Γ).comp (HeckeCosetModule.invAlgEquiv R).toAlgHom

/-- The action of `f` is the slash action of its inversion `[J g J] ↦ [J g⁻¹ J]`. -/
theorem levelFormsLeftHeckeAction_def (f : 𝕋 S J R) :
    levelFormsLeftHeckeAction σ Γ f =
      levelFormsHeckeAction (inverseAction σ) Γ (op (HeckeCosetModule.invLinearEquiv R f)) := by
  rw [levelFormsLeftHeckeAction, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    HeckeCosetModule.invAlgEquiv_apply]

/-- An element of the Hecke ring acts as the sum of the weighted Hecke operators of the double
cosets, weighted by its coefficients. -/
theorem levelFormsLeftHeckeAction_apply (f : 𝕋 S J R) :
    levelFormsLeftHeckeAction σ Γ f = f.sum fun D c ↦ c • levelFormsLeftHecke σ Γ D := by
  rw [levelFormsLeftHeckeAction_def, levelFormsHeckeAction_op,
    HeckeCosetModule.sum_invLinearEquiv]
  simp only [levelFormsLeftHecke_def]

/-- A multiple `c [D]` of a double coset acts as `c` times the weighted Hecke operator of `D`. -/
@[simp]
theorem levelFormsLeftHeckeAction_single (D : HeckeCoset S J J) (c : R) :
    levelFormsLeftHeckeAction σ Γ (HeckeCosetModule.single R D c) =
      c • levelFormsLeftHecke σ Γ D := by
  rw [levelFormsLeftHeckeAction_apply, HeckeCosetModule.sum_single_index R (zero_smul R _)]

/-- **The composition law.** The weighted Hecke operators compose like the convolution product of
the Hecke ring: applying `[D₂]` and then `[D₁]` is the operator of `[D₁] * [D₂]`, weighted by its
coefficients. -/
theorem levelFormsLeftHecke_comp (D₁ D₂ : HeckeCoset S J J) :
    (levelFormsLeftHecke σ Γ D₁).comp (levelFormsLeftHecke σ Γ D₂) =
      (HeckeCosetModule.mul R (HeckeCosetModule.single R D₁ 1)
        (HeckeCosetModule.single R D₂ 1)).sum fun E c ↦ c • levelFormsLeftHecke σ Γ E := by
  rw [← levelFormsLeftHeckeAction_apply, ← HeckeCosetModule.mul_def, map_mul,
    levelFormsLeftHeckeAction_single, levelFormsLeftHeckeAction_single, one_smul, one_smul,
    Module.End.mul_eq_comp]

end Representation
