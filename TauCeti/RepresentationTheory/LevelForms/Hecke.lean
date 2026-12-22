/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.InvariantsAction
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.LevelForms.Basic
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.NumberTheory.HeckeRing.LinearExtension

/-!
# Hecke operators on level forms

Let `G` be a group, `Γ` and `J` subgroups of `G`, and `Δ` a submonoid of `G` containing `J`
such that `(J, Δ)` is a Hecke pair (`IsHeckeTriple Δ J J`): every double coset `J η J` with
`η ∈ Δ` is a finite union of right cosets `J x_t`. Let `M` carry a right action of `Δ`, written
`m ∣ δ` and encoded as a representation `ρ` of `Δᵐᵒᵖ`, and restrict it to the level `J`
(`Representation.restrictLevel`); the level forms `S_Γ(J, M)` are then the functions
`f : G → M` with `f (γ * g * u) = f g ∣ u` for `γ ∈ Γ` and `u ∈ J`.

The **slash operator** `(f ∣ δ) g = f (g * δ⁻¹) ∣ δ` is a right action of `Δ` on all functions
`G → M` (`Representation.levelSlash`). It preserves left `Γ`-invariance, and the level forms are
exactly the left `Γ`-invariant functions fixed by the slash operators of the elements of `J`
(`Representation.mem_levelForms_restrictLevel_iff_levelSlash`).

For `J η J = ⊔ₜ J xₜ` the **Hecke operator** `T_η f = ∑ₜ f ∣ xₜ` preserves `S_Γ(J, M)` and does not
depend on the representatives `xₜ` (`Representation.coe_levelFormsHecke_eq_sum_of_rightCosets`).
Because the slash operators compose as a right action, `(f ∣ δ) ∣ ε = f ∣ (δ * ε)`, the Hecke
operators compose in the reverse order of the convolution product:
`T_{D₂} ∘ T_{D₁}` is the operator of `[D₁] * [D₂]` (`Representation.levelFormsHecke_comp`). So the
level forms are a right module over the Hecke ring: `η ↦ T_η` extends to an `R`-algebra
homomorphism `(𝕋 Δ J R)ᵐᵒᵖ →ₐ[R] Module.End R S_Γ(J, M)`
(`Representation.levelFormsHeckeAction`).

## Main definitions

* `Representation.restrictLevel ρ hJ`: the restriction of the right action of `Δ` to `J ≤ Δ`.
* `Representation.levelSlash ρ`: the slash operators, a representation of `Δᵐᵒᵖ` on `G → M`.
* `Representation.levelFormsHecke ρ Γ D`: the Hecke operator of a double coset `D = J η J`.
* `Representation.levelFormsHeckeAction ρ Γ`: the action of the opposite Hecke ring.

## Main results

* `Representation.mem_levelForms_restrictLevel_iff_levelSlash`: level forms are the left
  `Γ`-invariant functions fixed by the slash operators of `J`.
* `Representation.coe_levelFormsHecke_eq_sum_of_rightCosets`: `T_η f = ∑ₜ f ∣ xₜ` for any
  decomposition `J η J = ⊔ₜ J xₜ`.
* `Representation.levelFormsHecke_one`: the identity double coset acts as the identity.
* `Representation.levelFormsHecke_comp`: `T_{D₂} ∘ T_{D₁}` is the operator of `[D₁] * [D₂]`.

## Implementation notes

The coefficient action is only defined on `Δ`, not on `G`, so the slash operators do not come
from a representation of `G`, and the Hecke operators of a representation on its invariant vectors
(`HeckeCoset.invariantsHeckeOpposite`) do not apply to them directly. They apply to the left
translations of `G` on functions `G → (G → M)` (`Representation.funLeft`): a level form `f` is
sent to the function `δ ↦ f ∣ δ` on `Δ`, extended by zero to `G`. This function is invariant under
left translation by `J`, and the Hecke operator of `J η J` on left translations sends it to a
function whose value at `1` is `T_η f` and whose values on `Δ` are those of the function attached
to `T_η f`. The representative independence, the invariance and the composition law are read off
from those of `HeckeCoset.invariantsHeckeOpposite`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §§3.1, 3.4, for Hecke operators defined by right coset sums.
* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  §5.7.2, for Hecke operators on the spaces `S(U, A)` of algebraic modular forms.
-/

public section

open DoubleCoset MulOpposite

open scoped HeckeCosetModule Pointwise

namespace Representation

variable {G : Type*} [Group G] {Δ : Submonoid G} {J : Subgroup G}

/-! ### The slash operators -/

section Slash

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (ρ : Representation R Δᵐᵒᵖ M)

/-- The restriction of a right action of a submonoid `Δ` to a subgroup `J` contained in `Δ`, as a
right action of `J`: `m ∣ u` for `u ∈ J` is `m ∣ u` for `u` viewed in `Δ`. -/
def restrictLevel (hJ : J.toSubmonoid ≤ Δ) : Representation R Jᵐᵒᵖ M :=
  ρ.comp (MonoidHom.op (J.subtype.codRestrict Δ fun u ↦ hJ u.property))

@[simp]
theorem restrictLevel_apply (hJ : J.toSubmonoid ≤ Δ) (u : Jᵐᵒᵖ) :
    restrictLevel ρ hJ u = ρ (op ⟨(unop u : J), hJ (unop u).property⟩) :=
  (rfl)

/-- Restricting the right action of `Δ` to `J` and then to `J' ≤ J` is restricting it to `J'`, so
the level-change API (`levelFormsRes`, `levelFormsTrace`) applies to `restrictLevel`. -/
@[simp]
theorem restrictLevel_comp_inclusion (hJ : J.toSubmonoid ≤ Δ) {J' : Subgroup G} (h : J' ≤ J) :
    (restrictLevel ρ hJ).comp (MonoidHom.op (Subgroup.inclusion h)) =
      restrictLevel ρ (J := J') fun _ hu ↦ hJ (h hu) :=
  (rfl)

/-- **The slash operators.** For a right action `m ∣ δ = ρ (op δ) m` of a submonoid `Δ` of `G`, the
right action of `Δ` on functions `f : G → M` given by `(f ∣ δ) g = f (g * δ⁻¹) ∣ δ`. As a
representation of `Δᵐᵒᵖ` it composes as `(f ∣ δ) ∣ ε = f ∣ (δ * ε)` (`apply_op_apply_op`). -/
def levelSlash : Representation R Δᵐᵒᵖ (G → M) where
  toFun δ :=
    { toFun f g := ρ δ (f (g * ((unop δ : Δ) : G)⁻¹))
      map_add' _ _ := by
        ext
        simp
      map_smul' _ _ := by
        ext
        simp }
  map_one' := by
    ext
    simp
  map_mul' _ _ := by
    ext
    simp [mul_assoc]

@[simp]
theorem levelSlash_apply (δ : Δᵐᵒᵖ) (f : G → M) (g : G) :
    levelSlash ρ δ f g = ρ δ (f (g * ((unop δ : Δ) : G)⁻¹)) :=
  (rfl)

/-- The slash operators preserve invariance under left multiplication by an element `γ`. -/
theorem levelSlash_apply_mul_left {f : G → M} {γ : G} (hf : ∀ g, f (γ * g) = f g) (δ : Δᵐᵒᵖ)
    (g : G) : levelSlash ρ δ f (γ * g) = levelSlash ρ δ f g := by
  simp [mul_assoc, hf]

/-- On an element `u` of the level `J`, the slash operator is the action of `u⁻¹` under
`levelAction` of the restricted action: `f ∣ u = u⁻¹ • f`. -/
theorem levelSlash_op_eq_levelAction_inv (hJ : J.toSubmonoid ≤ Δ) (u : J) :
    levelSlash ρ (op ⟨u, hJ u.property⟩) = levelAction (restrictLevel ρ hJ) u⁻¹ := by
  ext f g
  simp

/-- **Level forms through the slash operators.** For `J ≤ Δ`, a function is a level form for the
restriction of `ρ` to `J` exactly when it is invariant under left multiplication by `Γ` and fixed
by the slash operator of every element of `J`. -/
theorem mem_levelForms_restrictLevel_iff_levelSlash (hJ : J.toSubmonoid ≤ Δ) (Γ : Subgroup G)
    {f : G → M} :
    f ∈ levelForms (restrictLevel ρ hJ) Γ ↔
      (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) ∧
        ∀ u : J, levelSlash ρ (op ⟨u, hJ u.property⟩) f = f := by
  rw [mem_levelForms_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u ↦ funext fun g ↦ ?_, fun h u g ↦ ?_⟩
  · simpa using (h u (g * (u : G)⁻¹)).symm
  · simpa using (congrFun (h u) (g * u)).symm

/-- The slash operator of an element of the level fixes every level form. -/
theorem levelSlash_apply_eq_self_of_mem_levelForms (hJ : J.toSubmonoid ≤ Δ) {Γ : Subgroup G}
    {f : G → M} (hf : f ∈ levelForms (restrictLevel ρ hJ) Γ) (u : J) :
    levelSlash ρ (op ⟨u, hJ u.property⟩) f = f :=
  ((mem_levelForms_restrictLevel_iff_levelSlash ρ hJ Γ).mp hf).2 u

end Slash

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R Δᵐᵒᵖ M)

/-! ### Reduction to Hecke operators on invariant vectors -/

section Lift

variable (hJ : J.toSubmonoid ≤ Δ) (Γ : Subgroup G)

/-- The function `δ ↦ f ∣ δ` on `Δ`, extended by zero to `G`. -/
private noncomputable def slashLift : (G → M) →ₗ[R] G → G → M where
  toFun f y := by
    classical
    exact if hy : y ∈ Δ then levelSlash ρ (op ⟨y, hy⟩) f else 0
  map_add' f f' := by
    funext y
    by_cases hy : y ∈ Δ <;> simp [hy]
  map_smul' c f := by
    funext y
    by_cases hy : y ∈ Δ <;> simp [hy]

private theorem slashLift_of_mem (f : G → M) {y : G} (hy : y ∈ Δ) :
    slashLift ρ f y = levelSlash ρ (op ⟨y, hy⟩) f := by
  simp [slashLift, hy]

private theorem slashLift_of_notMem (f : G → M) {y : G} (hy : y ∉ Δ) : slashLift ρ f y = 0 := by
  simp [slashLift, hy]

/-- The lift of a level form is invariant under left translation by `J`. -/
private theorem slashLift_mem_invariants {f : G → M} (hf : f ∈ levelForms (restrictLevel ρ hJ) Γ) :
    slashLift ρ f ∈ invariants (((trivial R G (G → M)).funLeft G).comp J.subtype) := by
  refine (mem_invariants _ _).mpr fun u ↦ funLeft_trivial_comp_apply_eq_self R J.subtype
    fun y ↦ ?_
  rw [Subgroup.subtype_apply, smul_eq_mul]
  have hu := Submonoid.mul_mem_cancel_left_of_inv_mem (y := y) (hJ u.property)
    (hJ (J.inv_mem u.property))
  by_cases hy : y ∈ Δ
  · have huy : (u : G) * y ∈ Δ := hu.mpr hy
    rw [slashLift_of_mem ρ f huy, slashLift_of_mem ρ f hy,
      ← Submonoid.mk_mul_mk Δ _ _ (hJ u.property) hy, ← apply_op_apply_op,
      levelSlash_apply_eq_self_of_mem_levelForms ρ hJ hf]
  · rw [slashLift_of_notMem ρ f hy, slashLift_of_notMem ρ f (by rwa [hu])]

/-- The lift of a level form, as an invariant vector of the left translations by `J`. -/
private noncomputable def slashLiftInvariants :
    levelForms (restrictLevel ρ hJ) Γ →ₗ[R]
      invariants (((trivial R G (G → M)).funLeft G).comp J.subtype) :=
  (slashLift ρ ∘ₗ (levelForms (restrictLevel ρ hJ) Γ).subtype).codRestrict _
    fun f ↦ slashLift_mem_invariants ρ hJ Γ f.property

private theorem coe_slashLiftInvariants (f : levelForms (restrictLevel ρ hJ) Γ) :
    (slashLiftInvariants ρ hJ Γ f : G → G → M) = slashLift ρ (f : G → M) :=
  (rfl)

/-- The Hecke operator of left translations, applied to the lift of a level form and evaluated at
`z ∈ Δ`, is `(∑ᵢ f ∣ aᵢ) ∣ z` for any decomposition `J η J = ⊔ᵢ J aᵢ`. -/
private theorem invariantsHeckeOpposite_slashLiftInvariants_apply (D : HeckeCoset Δ J J)
    {ι : Type*} [Fintype ι] (a : ι → Δ)
    (hcover : doubleCoset (D.rep : G) J J = ⋃ i, op (a i : G) • (J : Set G))
    (hinj : Function.Injective fun i ↦ op (a i : G) • (J : Set G))
    (f : levelForms (restrictLevel ρ hJ) Γ) {z : G} (hz : z ∈ Δ) :
    (D.invariantsHeckeOpposite ((trivial R G (G → M)).funLeft G) (slashLiftInvariants ρ hJ Γ f) :
        G → G → M) z =
      levelSlash ρ (op ⟨z, hz⟩) (∑ i, levelSlash ρ (op (a i)) (f : G → M)) := by
  rw [D.invariantsHeckeOpposite_eq_sum_of_rightCosets _ hcover hinj, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : (a i : G) * z ∈ Δ := mul_mem (a i).property hz
  simp only [funLeft_trivial_apply, inv_inv, smul_eq_mul, coe_slashLiftInvariants]
  rw [slashLift_of_mem ρ _ hmem, apply_op_apply_op, Submonoid.mk_mul_mk]

end Lift

/-! ### Hecke operators -/

section Hecke

variable [IsHeckeTriple Δ J J] (Γ : Subgroup G)

/-- The chosen right-coset representatives `DoubleCoset.rightCosetRep D w` of a double coset
`D = J η J`, as elements of `Δ`. -/
private noncomputable def rightCosetRepΔ (D : HeckeCoset Δ J J)
    (w : DecompQuotient J J (D.out : G)⁻¹) : Δ :=
  ⟨rightCosetRep D w, rightCosetRep_mem D (D.out).property (IsHeckeTriple.right_le J) w⟩

private theorem doubleCoset_eq_iUnion_rightCosetRepΔ (D : HeckeCoset Δ J J) :
    doubleCoset (D.rep : G) J J = ⋃ w, op (rightCosetRepΔ D w : G) • (J : Set G) := by
  rw [HeckeCoset.rep_def]
  exact doubleCoset_eq_iUnion_rightCosetRep D

private theorem op_rightCosetRepΔ_smul_injective (D : HeckeCoset Δ J J) :
    Function.Injective fun w ↦ op (rightCosetRepΔ D w : G) • (J : Set G) :=
  op_rightCosetRep_smul_injective D

/-- The value of the Hecke operator of left translations on the lift of a level form, evaluated at
`z ∈ Δ`, at the chosen right-coset representatives. -/
private theorem invariantsHeckeOpposite_slashLiftInvariants_apply_rightCosetRep
    (D : HeckeCoset Δ J J) [Fintype (DecompQuotient J J (D.out : G)⁻¹)]
    (f : levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ) {z : G} (hz : z ∈ Δ) :
    (D.invariantsHeckeOpposite ((trivial R G (G → M)).funLeft G)
        (slashLiftInvariants ρ (IsHeckeTriple.left_le (H₁ := J) J) Γ f) : G → G → M) z =
      levelSlash ρ (op ⟨z, hz⟩) (∑ w, levelSlash ρ (op (rightCosetRepΔ D w)) (f : G → M)) :=
  invariantsHeckeOpposite_slashLiftInvariants_apply ρ _ Γ D _
    (doubleCoset_eq_iUnion_rightCosetRepΔ D) (op_rightCosetRepΔ_smul_injective D) f hz

/-- The sum `∑ₜ f ∣ xₜ` over the chosen right-coset representatives of a level form is a level
form. -/
private theorem sum_levelSlash_rightCosetRepΔ_mem (D : HeckeCoset Δ J J)
    [Fintype (DecompQuotient J J (D.out : G)⁻¹)]
    (f : levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ) :
    ∑ w, levelSlash ρ (op (rightCosetRepΔ D w)) (f : G → M) ∈
      levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ := by
  rw [mem_levelForms_restrictLevel_iff_levelSlash]
  refine ⟨fun γ hγ g ↦ ?_, fun u ↦ ?_⟩
  · simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun w _ ↦
      levelSlash_apply_mul_left ρ (fun g ↦ levelForms_apply_mul_left f hγ g) _ g
  · -- `(T f) ∣ u` is the Hecke operator of left translations evaluated at `u`, which by
    -- `J`-invariance is its value at `1`.
    set Φ := D.invariantsHeckeOpposite ((trivial R G (G → M)).funLeft G)
      (slashLiftInvariants ρ (IsHeckeTriple.left_le (H₁ := J) J) Γ f)
    have hinv : (Φ : G → G → M) u = (Φ : G → G → M) 1 := by
      have := congrFun ((mem_invariants _ _).mp Φ.property u⁻¹) 1
      simpa using this
    rw [invariantsHeckeOpposite_slashLiftInvariants_apply_rightCosetRep ρ Γ D f
        (IsHeckeTriple.left_le J u.property),
      invariantsHeckeOpposite_slashLiftInvariants_apply_rightCosetRep ρ Γ D f Δ.one_mem] at hinv
    simpa [← Submonoid.one_def] using hinv

/-- **The Hecke operator of a double coset on level forms.** For a double coset
`D = J η J = ⊔ₜ J xₜ` of the Hecke pair `(J, Δ)`, the operator `T_η f = ∑ₜ f ∣ xₜ` on the level
forms `S_Γ(J, M)`, summing the slash operators of the right-coset representatives. It does not
depend on the representatives (`Representation.coe_levelFormsHecke_eq_sum_of_rightCosets`). -/
noncomputable def levelFormsHecke (D : HeckeCoset Δ J J) :
    levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ →ₗ[R]
      levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ :=
  letI := Fintype.ofFinite (DecompQuotient J J (D.out : G)⁻¹)
  { toFun f := ⟨∑ w, levelSlash ρ (op (rightCosetRepΔ D w)) (f : G → M),
      sum_levelSlash_rightCosetRepΔ_mem ρ Γ D f⟩
    map_add' f f' := by
      ext1
      simp [Finset.sum_add_distrib]
    map_smul' c f := by
      ext1
      simp [Finset.smul_sum] }

/-- The Hecke operator of `D` is the Hecke operator of left translations, applied to the lift of
a level form and evaluated at `z ∈ Δ`, and then slashed back by `z`. -/
private theorem invariantsHeckeOpposite_slashLiftInvariants_apply_eq (D : HeckeCoset Δ J J)
    (f : levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ) {z : G}
    (hz : z ∈ Δ) :
    (D.invariantsHeckeOpposite ((trivial R G (G → M)).funLeft G)
        (slashLiftInvariants ρ (IsHeckeTriple.left_le (H₁ := J) J) Γ f) : G → G → M) z =
      levelSlash ρ (op ⟨z, hz⟩) (levelFormsHecke ρ Γ D f : G → M) := by
  let := Fintype.ofFinite (DecompQuotient J J (D.out : G)⁻¹)
  rw [invariantsHeckeOpposite_slashLiftInvariants_apply_rightCosetRep ρ Γ D f hz]
  simp only [levelFormsHecke, LinearMap.coe_mk, AddHom.coe_mk]

/-- **Independence of the representatives.** If the right cosets `J aᵢ`, `aᵢ ∈ Δ`, are pairwise
distinct and cover the double coset `D = J η J`, then `T_η f = ∑ᵢ f ∣ aᵢ`. -/
theorem coe_levelFormsHecke_eq_sum_of_rightCosets (D : HeckeCoset Δ J J) {ι : Type*} [Fintype ι]
    (a : ι → Δ) (hcover : doubleCoset (D.rep : G) J J = ⋃ i, op (a i : G) • (J : Set G))
    (hinj : Function.Injective fun i ↦ op (a i : G) • (J : Set G))
    (f : levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ) :
    (levelFormsHecke ρ Γ D f : G → M) = ∑ i, levelSlash ρ (op (a i)) (f : G → M) := by
  have h := (invariantsHeckeOpposite_slashLiftInvariants_apply_eq ρ Γ D f Δ.one_mem).symm.trans
    (invariantsHeckeOpposite_slashLiftInvariants_apply ρ _ Γ D a hcover hinj f Δ.one_mem)
  simpa [← Submonoid.one_def] using h

/-- The Hecke operator at the chosen right-coset representatives
`DoubleCoset.rightCosetRep D w` of `D`. -/
theorem coe_levelFormsHecke_apply (D : HeckeCoset Δ J J)
    [Fintype (DecompQuotient J J (D.out : G)⁻¹)]
    (f : levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ) :
    (levelFormsHecke ρ Γ D f : G → M) =
      ∑ w, levelSlash ρ (op ⟨rightCosetRep D w,
        rightCosetRep_mem D (D.out).property (IsHeckeTriple.right_le J) w⟩) (f : G → M) :=
  coe_levelFormsHecke_eq_sum_of_rightCosets ρ Γ D (rightCosetRepΔ D)
    (doubleCoset_eq_iUnion_rightCosetRepΔ D) (op_rightCosetRepΔ_smul_injective D) f

/-- The Hecke operator of `D` evaluated at `1` on the lift of a level form. -/
private theorem coe_levelFormsHecke_eq_invariantsHeckeOpposite (D : HeckeCoset Δ J J)
    (f : levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ) :
    (levelFormsHecke ρ Γ D f : G → M) =
      (D.invariantsHeckeOpposite ((trivial R G (G → M)).funLeft G)
        (slashLiftInvariants ρ (IsHeckeTriple.left_le (H₁ := J) J) Γ f) : G → G → M) 1 := by
  rw [invariantsHeckeOpposite_slashLiftInvariants_apply_eq ρ Γ D f Δ.one_mem]
  simp [← Submonoid.one_def]

/-- **The identity double coset acts as the identity.** -/
@[simp]
theorem levelFormsHecke_one : levelFormsHecke ρ Γ (1 : HeckeCoset Δ J J) = LinearMap.id := by
  ext f : 1
  apply Subtype.ext
  rw [coe_levelFormsHecke_eq_invariantsHeckeOpposite, HeckeCoset.invariantsHeckeOpposite_one]
  simp [coe_slashLiftInvariants, slashLift_of_mem ρ _ Δ.one_mem, ← Submonoid.one_def]

/-- **The composition law.** The Hecke operators of level forms compose in the reverse order of the
convolution product: applying `T_{D₁}` and then `T_{D₂}` is the operator of `[D₁] * [D₂]`, weighted
by its coefficients. -/
theorem levelFormsHecke_comp (D₁ D₂ : HeckeCoset Δ J J) :
    (levelFormsHecke ρ Γ D₂).comp (levelFormsHecke ρ Γ D₁) =
      (HeckeCosetModule.mul R (HeckeCosetModule.single R D₁ 1)
        (HeckeCosetModule.single R D₂ 1)).sum fun E c ↦ c • levelFormsHecke ρ Γ E := by
  ext f : 1
  apply Subtype.ext
  set Φ := slashLiftInvariants ρ (IsHeckeTriple.left_le (H₁ := J) J) Γ f with hΦ
  -- The lift of `T_{D₁} f` agrees on `Δ` with the Hecke operator of left translations applied to
  -- the lift of `f`.
  have hagree : ∀ z ∈ Δ,
      (slashLiftInvariants ρ (IsHeckeTriple.left_le (H₁ := J) J) Γ (levelFormsHecke ρ Γ D₁ f) :
        G → G → M) z = (D₁.invariantsHeckeOpposite ((trivial R G (G → M)).funLeft G) Φ :
          G → G → M) z := fun z hz ↦ by
    rw [invariantsHeckeOpposite_slashLiftInvariants_apply_eq ρ Γ D₁ f hz, coe_slashLiftInvariants,
      slashLift_of_mem ρ _ hz]
  -- The outer operator, evaluated at `1`, only sees values at right-coset representatives,
  -- which lie in `Δ`.
  have hcongr :
      (D₂.invariantsHeckeOpposite ((trivial R G (G → M)).funLeft G)
          (slashLiftInvariants ρ (IsHeckeTriple.left_le (H₁ := J) J) Γ (levelFormsHecke ρ Γ D₁ f)) :
        G → G → M) 1 =
      (D₂.invariantsHeckeOpposite ((trivial R G (G → M)).funLeft G)
          (D₁.invariantsHeckeOpposite ((trivial R G (G → M)).funLeft G) Φ) : G → G → M) 1 := by
    let := Fintype.ofFinite (DecompQuotient J J (D₂.out : G)⁻¹)
    simp only [HeckeCoset.invariantsHeckeOpposite_funLeft_apply_one]
    exact Finset.sum_congr rfl fun w _ ↦
      hagree _ (rightCosetRep_mem D₂ (D₂.out).property (IsHeckeTriple.right_le J) w)
  rw [LinearMap.comp_apply, coe_levelFormsHecke_eq_invariantsHeckeOpposite, hcongr,
    ← LinearMap.comp_apply, HeckeCoset.invariantsHeckeOpposite_comp]
  simp only [HeckeCosetModule.sum_def, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply,
    coe_levelFormsHecke_eq_invariantsHeckeOpposite, ← hΦ]

/-- The linear extension of the Hecke operators of the double cosets to the Hecke ring. -/
private noncomputable def levelFormsHeckeLinearMap :
    𝕋 Δ J R →ₗ[R]
      Module.End R (levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ) :=
  Finsupp.linearCombination R fun D ↦ levelFormsHecke ρ Γ D

private theorem levelFormsHeckeLinearMap_apply (f : 𝕋 Δ J R) :
    levelFormsHeckeLinearMap ρ Γ f = f.sum fun D c ↦ c • levelFormsHecke ρ Γ D :=
  Finsupp.linearCombination_apply R f

private theorem levelFormsHeckeLinearMap_single (D : HeckeCoset Δ J J) (c : R) :
    levelFormsHeckeLinearMap ρ Γ (HeckeCosetModule.single R D c) = c • levelFormsHecke ρ Γ D :=
  HeckeCosetModule.sum_single_index R (zero_smul R _)

/-- The linear extension reverses products, by the composition law. -/
private theorem levelFormsHeckeLinearMap_mul (f g : 𝕋 Δ J R) :
    levelFormsHeckeLinearMap ρ Γ (f * g) =
      levelFormsHeckeLinearMap ρ Γ g * levelFormsHeckeLinearMap ρ Γ f :=
  (levelFormsHeckeLinearMap ρ Γ).map_mul_reverse_of_basis (fun D₁ D₂ ↦ by
    rw [HeckeCosetModule.mul_def, levelFormsHeckeLinearMap_single, levelFormsHeckeLinearMap_single,
      one_smul, one_smul, Module.End.mul_eq_comp, levelFormsHecke_comp,
      levelFormsHeckeLinearMap_apply]) f g

/-- **The Hecke ring acts on level forms on the right.** For a Hecke pair `(J, Δ)` and a right
action of `Δ` on `M`, the element `op (∑_D c_D [D])` of the opposite Hecke ring `(𝕋 Δ J R)ᵐᵒᵖ` acts
on the level forms `S_Γ(J, M)` by `∑_D c_D T_D`, where `T_D` is the Hecke operator
`Representation.levelFormsHecke` of the double coset `D`. This is an `R`-algebra homomorphism: the
Hecke operators compose in the reverse order of the convolution product
(`Representation.levelFormsHecke_comp`). -/
noncomputable def levelFormsHeckeAction :
    (𝕋 Δ J R)ᵐᵒᵖ →ₐ[R]
      Module.End R (levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ) :=
  AlgHom.ofLinearMap
    (levelFormsHeckeLinearMap ρ Γ ∘ₗ (MulOpposite.opLinearEquiv R).symm.toLinearMap)
    (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_one, HeckeCosetModule.one_def,
        levelFormsHeckeLinearMap_single, one_smul, levelFormsHecke_one, Module.End.one_eq_id])
    (fun f g ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_mul, levelFormsHeckeLinearMap_mul])

/-- `op f` acts as the sum of the Hecke operators of the double cosets, weighted by the
coefficients of `f`. -/
theorem levelFormsHeckeAction_op (f : 𝕋 Δ J R) :
    levelFormsHeckeAction ρ Γ (op f) = f.sum fun D c ↦ c • levelFormsHecke ρ Γ D :=
  levelFormsHeckeLinearMap_apply ρ Γ f

/-- A multiple `c [D]` of a double coset acts as `c` times the Hecke operator of `D`. -/
@[simp]
theorem levelFormsHeckeAction_op_single (D : HeckeCoset Δ J J) (c : R) :
    levelFormsHeckeAction ρ Γ (op (HeckeCosetModule.single R D c)) = c • levelFormsHecke ρ Γ D :=
  levelFormsHeckeLinearMap_single ρ Γ D c

end Hecke

end Representation
