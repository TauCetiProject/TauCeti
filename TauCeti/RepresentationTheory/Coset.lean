/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.CosetRepresentation
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.LinearAlgebra.End.FiniteOrder
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.RepresentationTheory.Basic

/-!
# Invariant vectors and maps on cosets

For a representation `ρ` of a group `G` and a vector `x` fixed by a subgroup `H`, the value
`ρ a x` depends only on the left coset `aH`. This holds over any semiring.

For a representation `ρ` of a submonoid `Δ` of a group and a subgroup `Γ` contained in `Δ`,
let `q` be a semilinear map satisfying `q ∘ ρ(γ) = q` for `γ ∈ Γ`. Then `q ∘ ρ(x)` depends
only on the right coset `Γ x`. In particular, sums of these maps can be compared using coset
decompositions, as in `HeckeCoset.heckeSum_eq_sum_of_rightCosets`.

The target of `q` may be a module over a different semiring: the coset argument uses only
composition and the invariance of `q`.
-/

public section

open scoped Pointwise

namespace Representation

section FixedVectors

variable {R G V : Type*} [Semiring R] [Group G] [AddCommMonoid V] [Module R V]
  (ρ : Representation R G V) {H : Subgroup G}

/-- The image of an `H`-fixed vector under `ρ` depends only on the left coset `aH`.

This adapts Mathlib's `Representation.apply_eq_of_coe_eq`, which assumes `ρ` is trivial on all
of `H`, to a single `H`-fixed vector; the proof follows the same argument. -/
theorem apply_eq_apply_of_quotientGroup_mk_eq {x : V}
    (hx : ∀ h : H, ρ h x = x) {a b : G}
    (hab : (a : G ⧸ H) = (b : G ⧸ H)) : ρ a x = ρ b x := by
  simpa using (congrArg (ρ a) (hx ⟨_, QuotientGroup.eq.mp hab⟩)).symm

end FixedVectors

variable {G : Type*} [Group G] {Δ : Submonoid G} {Γ : Subgroup G}
  {R S V W : Type*} [Semiring R] [Semiring S] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module S W] {σ : R →+* S} (ρ : Representation R Δ V)

/-- For a `Γ`-invariant semilinear map `q`, the map `q ∘ ρ(x)` depends only on the right
coset `Γ x`. -/
theorem comp_eq_of_rightCoset_eq (hΓ : Γ.toSubmonoid ≤ Δ) {q : V →ₛₗ[σ] W}
    (hq : ∀ γ (hγ : γ ∈ Γ), q ∘ₛₗ ρ ⟨γ, hΓ hγ⟩ = q) {x y : G}
    (hx : x ∈ Δ) (hy : y ∈ Δ)
    (h : MulOpposite.op x • (Γ : Set G) = MulOpposite.op y • (Γ : Set G)) :
    q ∘ₛₗ ρ ⟨x, hx⟩ = q ∘ₛₗ ρ ⟨y, hy⟩ := by
  have hγ : y * x⁻¹ ∈ Γ := (rightCoset_eq_iff Γ).mp h
  have hyx : (⟨y, hy⟩ : Δ) = ⟨y * x⁻¹, hΓ hγ⟩ * ⟨x, hx⟩ :=
    Subtype.ext (inv_mul_cancel_right y x).symm
  rw [hyx, map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hq _ hγ]

end Representation

end

/-! ### Linearized right-coset representations -/

public section

namespace Subgroup

variable {G R : Type*} [Group G] [Semiring R] (H : Subgroup G)

/-- The right-coset permutation representation, linearized over a semiring. -/
public def rightCosetRepresentation : Representation R G (H.RightCosetSpace → R) :=
  ((Representation.trivial R Gᵐᵒᵖ R).funLeft H.RightCosetSpace).comp
    (MulEquiv.inv' G).toMonoidHom

@[simp] theorem rightCosetRepresentation_apply (g : G)
    (v : Subgroup.RightCosetSpace H → R) (x : Subgroup.RightCosetSpace H) :
    H.rightCosetRepresentation (R := R) g v x = v (H.rightCosetPerm g x) := by
  simp [rightCosetRepresentation, H.op_smul_eq_rightCosetPerm]

/-- The linearized right-coset operator is the identity exactly when its underlying permutation
is the identity. -/
theorem rightCosetRepresentation_eq_one_iff [Nontrivial R] (g : G) :
    H.rightCosetRepresentation (R := R) g = 1 ↔ H.rightCosetPerm g = 1 := by
  constructor
  · intro h
    classical
    ext x
    by_contra hx
    have hx' : H.rightCosetPerm g x ≠ x := by simpa using hx
    let v : Subgroup.RightCosetSpace H → R := Pi.single (H.rightCosetPerm g x) 1
    have hv := congrArg
      (fun L : Module.End R (Subgroup.RightCosetSpace H → R) ↦ L v x) h
    simp only [H.rightCosetRepresentation_apply, one_apply_eq_self] at hv
    -- Evaluate the two coordinate functions after the operator equality has been specialized.
    change v (H.rightCosetPerm g x) = v x at hv
    rw [show v (H.rightCosetPerm g x) = 1 by simp [v],
      show v x = 0 by simp [v, hx']] at hv
    exact one_ne_zero hv
  · intro h
    ext v x
    simp [H.rightCosetRepresentation_apply, h]

/-- The kernel of the linearized right-coset representation is the normal core. -/
theorem ker_rightCosetRepresentation [Nontrivial R] :
    (H.rightCosetRepresentation (R := R)).ker = H.normalCore := by
  let e : G ⧸ H ≃ Subgroup.RightCosetSpace H :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  rw [← e.ker_permutationRepresentation_quotient]
  ext g
  simp only [MonoidHom.mem_ker]
  have htransport : H.rightCosetPerm g = (e.permutationRepresentation g)⁻¹ := by
    ext x
    have h := congrArg (fun p : Equiv.Perm (Subgroup.RightCosetSpace H) ↦ p x)
      (Equiv.permCongr_rightCosetPerm (H := H)
        (Equiv.refl (Subgroup.RightCosetSpace H)) g)
    simpa [e, Equiv.permCongr_apply] using h
  constructor
  · intro h
    have hr := (H.rightCosetRepresentation_eq_one_iff (R := R) g).mp h
    rw [htransport] at hr
    exact inv_eq_one.mp hr
  · intro h
    have hr : H.rightCosetPerm g = 1 := by rw [htransport, h, inv_one]
    exact (H.rightCosetRepresentation_eq_one_iff (R := R) g).mpr hr

instance finiteIndex_ker_rightCosetRepresentation [H.FiniteIndex] :
    (H.rightCosetRepresentation (R := R)).ker.FiniteIndex := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · let := hR
    have hker : (H.rightCosetRepresentation (R := R)).ker = ⊤ := by
      ext g
      simp [MonoidHom.mem_ker, Subsingleton.elim (H.rightCosetRepresentation (R := R) g) 1]
    rw [hker]
    infer_instance
  · let := hR
    rw [H.ker_rightCosetRepresentation (R := R)]
    infer_instance

/-- A finite right-coset space gives a finite image of the linearized representation. -/
theorem finite_range_rightCosetRepresentation [H.FiniteIndex] :
    (Set.range (H.rightCosetRepresentation (R := R))).Finite := by
  let _ := H.fintypeQuotientOfFiniteIndex
  let : Fintype (Subgroup.RightCosetSpace H) := QuotientGroup.fintypeQuotientRightRel
  let L : Equiv.Perm H.RightCosetSpace → Module.End R (H.RightCosetSpace → R) :=
    fun e ↦ LinearMap.funLeft R R e
  refine (Set.finite_range L).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨H.rightCosetPerm g, by ext v x; simp [L]⟩

/-- Every right-coset operator has finite order when the subgroup has finite index. -/
theorem isOfFinOrder_rightCosetRepresentation [H.FiniteIndex] (g : G) :
    IsOfFinOrder (H.rightCosetRepresentation (R := R) g) := by
  let _ := H.fintypeQuotientOfFiniteIndex
  let : Fintype H.RightCosetSpace := QuotientGroup.fintypeQuotientRightRel
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (H.rightCosetPerm g))
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← map_pow]
  ext v x
  simp only [H.rightCosetRepresentation_apply, one_apply_eq_self]
  rw [H.rightCosetPerm_pow, hpow]
  rfl

/-- A central subgroup element acts trivially in the right-coset representation. -/
theorem rightCosetRepresentation_eq_one_of_mem_center {z : G}
    (hz : z ∈ Subgroup.center G) (hzH : z ∈ H) :
    H.rightCosetRepresentation (R := R) z = 1 := by
  ext v x
  rw [H.rightCosetRepresentation_apply, one_apply_eq_self]
  congr 1
  refine Quotient.inductionOn x fun a ↦ ?_
  rw [H.rightCosetPerm_mk]
  apply Quotient.sound
  change QuotientGroup.rightRel H (a * z) a
  rw [QuotientGroup.rightRel_apply]
  have he : a * (a * z)⁻¹ = z⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, Subgroup.mem_center_iff.mp (inv_mem hz) a,
      mul_assoc, mul_inv_cancel, mul_one]
  rw [he]
  exact inv_mem hzH

end Subgroup

namespace Subgroup

variable {G K : Type*} [Group G] [Field K] (H : Subgroup G)

/-- A finite-order right-coset operator is semisimple when its order is nonzero in the field. -/
theorem isSemisimple_rightCosetRepresentation (g : G)
    (hg : (orderOf (H.rightCosetRepresentation (R := K) g) : K) ≠ 0) :
    Module.End.IsSemisimple (H.rightCosetRepresentation (R := K) g) :=
  Module.End.isSemisimple_of_pow_eq_one hg (pow_orderOf_eq_one _)

end Subgroup
