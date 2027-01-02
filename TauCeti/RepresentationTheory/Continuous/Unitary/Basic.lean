/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Unitary continuous representations

This file defines when a continuous representation preserves a real or complex inner product. It
characterizes unitarity through norm preservation, isometries, and Mathlib's `unitary` submonoid of
continuous linear operators, and records the basic inner-product identities, the coefficient bound,
and that unitarity passes to restrictions. Pairing with an invariant vector is constant along
orbits (`IsUnitary.inner_apply_of_mem_invariants`). For a group, each action map of a unitary
representation is bundled as a linear isometric equivalence, `IsUnitary.toLinearIsometryEquiv`, and
the adjoint of an intertwining map between unitary representations intertwines them in the reverse
direction, `ContIntertwiningMap.adjoint`. The product of a word whose letters each move a vector by
at most `m` moves it by at most the length of the word times `m`
(`IsUnitary.norm_map_list_prod_sub_le`), and a unitary group representation moves a vector by `g⁻¹`
as much as by `g` (`IsUnitary.norm_map_inv_sub`).

The operator-norm displacement `‖π g - 1‖` of a unitary representation is subadditive
(`IsUnitary.norm_map_mul_sub_one_le`). For a group it satisfies `‖π (a⁻¹ * b) - 1‖ = ‖π b - π a‖`
(`IsUnitary.norm_map_inv_mul_sub_one`), and it is invariant under inversion and conjugation
(`IsUnitary.norm_map_inv_sub_one`, `IsUnitary.norm_map_conj_sub_one`).

The operator characterizations reuse Mathlib's adjoint and unitary-operator theory.

The mathematical development follows Daniel Bump, *Lie Groups*, second edition, Chapters 2–4.
-/

public section

open scoped InnerProductSpace

namespace ContRepresentation

variable {R G V : Type*} [Ring R] [Group G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V]

/-- Applying a continuous group representation at an element and then at its inverse cancels.

This restates `Representation.self_inv_apply` for the continuous action coercion, which `simp` does
not otherwise reach; it is an implementation detail of the inverse-transfer proofs below. -/
private theorem self_inv_apply (π : ContRepresentation R G V) (g : G) (v : V) :
    π g (π g⁻¹ v) = v :=
  Representation.self_inv_apply π.toRepresentation g v

section Monoid

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- A continuous representation is unitary when every action operator preserves the inner
product. -/
def IsUnitary (π : ContRepresentation 𝕜 G V) : Prop :=
  ∀ g v w, ⟪π g v, π g w⟫_𝕜 = ⟪v, w⟫_𝕜

/-- A representation is unitary exactly when every action map preserves norms. -/
theorem isUnitary_iff_norm_map (π : ContRepresentation 𝕜 G V) :
    IsUnitary π ↔ ∀ g v, ‖π g v‖ = ‖v‖ := by
  constructor
  · intro hπ g
    exact (LinearMap.norm_map_iff_inner_map_map (π g)).mpr (hπ g)
  · intro hπ g
    exact (LinearMap.norm_map_iff_inner_map_map (π g)).mp (hπ g)

/-- A representation is unitary exactly when every action map is an isometry. -/
theorem isUnitary_iff_isometry (π : ContRepresentation 𝕜 G V) :
    IsUnitary π ↔ ∀ g, Isometry (π g) := by
  rw [isUnitary_iff_norm_map]
  exact forall_congr' fun g ↦ (AddMonoidHomClass.isometry_iff_norm (π g)).symm

namespace IsUnitary

variable {π : ContRepresentation 𝕜 G V}

/-- A unitary representation preserves the inner product. -/
@[simp]
theorem inner_map_map (hπ : IsUnitary π) (g : G) (v w : V) :
    ⟪π g v, π g w⟫_𝕜 = ⟪v, w⟫_𝕜 :=
  hπ g v w

/-- The inner product with an invariant vector is constant along the orbits of a unitary
representation. -/
theorem inner_apply_of_mem_invariants (hπ : IsUnitary π) {w : V} (hw : w ∈ π.invariants) (g : G)
    (v : V) : ⟪w, π g v⟫_𝕜 = ⟪w, v⟫_𝕜 := by
  conv_lhs => rw [← hw g]
  exact hπ.inner_map_map g w v

/-- Every action map of a unitary representation preserves norms. -/
@[simp]
theorem norm_map (hπ : IsUnitary π) (g : G) (v : V) :
    ‖π g v‖ = ‖v‖ :=
  (isUnitary_iff_norm_map π).mp hπ g v

/-- Every action operator of a unitary representation has operator norm at most `1`. -/
theorem norm_le_one (hπ : IsUnitary π) (g : G) : ‖π g‖ ≤ 1 :=
  (π g).opNorm_le_bound zero_le_one fun v ↦ by simp [hπ.norm_map]

/-- The displacement of a unitary representation is subadditive:
`‖π (x * y) - 1‖ ≤ ‖π x - 1‖ + ‖π y - 1‖`. -/
theorem norm_map_mul_sub_one_le (hπ : IsUnitary π) (x y : G) :
    ‖π (x * y) - 1‖ ≤ ‖π x - 1‖ + ‖π y - 1‖ := by
  simpa only [map_mul, map_one, mul_one] using
    TauCeti.norm_mul_sub_mul_le (a := π x) (d := π 1) (hπ.norm_le_one 1) (hπ.norm_le_one y)

/-- Every action operator of a unitary representation on a nonzero space has operator norm `1`. -/
theorem norm_eq_one [Nontrivial V] (hπ : IsUnitary π) (g : G) : ‖π g‖ = 1 :=
  ContinuousLinearMap.homothety_norm _ fun v ↦ by rw [hπ.norm_map, one_mul]

/-- The action operators of a unitary representation are uniformly bounded, in the form taken
by the integrated-form API. -/
theorem exists_norm_le (hπ : IsUnitary π) : ∃ C, ∀ g, ‖π g‖ ≤ C :=
  ⟨1, hπ.norm_le_one⟩

/-- Every action map of a unitary representation is an isometry. -/
theorem isometry (hπ : IsUnitary π) (g : G) : Isometry (π g) :=
  (isUnitary_iff_isometry π).mp hπ g

/-- Every action map of a unitary representation is injective. -/
theorem injective (hπ : IsUnitary π) (g : G) : Function.Injective (π g) :=
  (hπ.isometry g).injective

/-- Restriction along a monoid homomorphism preserves unitarity. -/
theorem restrict {H : Type*} [Monoid H] (hπ : IsUnitary π) (φ : H →* G) :
    IsUnitary (π.restrict φ) :=
  fun h ↦ hπ (φ h)

/-- The restriction of a unitary representation to an invariant submodule is unitary. -/
theorem subrepresentation (hπ : IsUnitary π) {W : Submodule 𝕜 V}
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) : IsUnitary (subrepresentation π W hW) :=
  (isUnitary_iff_norm_map _).mpr fun g v => by
    rw [← Submodule.norm_coe, ← Submodule.norm_coe (s := W) v, coe_subrepresentation_apply,
      hπ.norm_map]

/-- A matrix coefficient of a unitary representation is bounded by the product of the vector
norms. -/
theorem norm_inner_map_le (hπ : IsUnitary π) (g : G) (v w : V) :
    ‖⟪π g v, w⟫_𝕜‖ ≤ ‖v‖ * ‖w‖ := by
  calc
    ‖⟪π g v, w⟫_𝕜‖ ≤ ‖π g v‖ * ‖w‖ := norm_inner_le_norm _ _
    _ = ‖v‖ * ‖w‖ := by rw [hπ.norm_map]

/-- **Displacement along a word.** If each letter of a word `l` moves `v` by at most `m` under a
unitary representation, then the product of the word moves `v` by at most `|l| m`. -/
theorem norm_map_list_prod_sub_le (hπ : IsUnitary π) {l : List G} {v : V} {m : ℝ}
    (h : ∀ g ∈ l, ‖π g v - v‖ ≤ m) : ‖π l.prod v - v‖ ≤ l.length * m := by
  have hmul (g k : G) : ‖π (g * k) v - v‖ ≤ ‖π g v - v‖ + ‖π k v - v‖ := by
    rw [map_mul, mul_apply_eq_comp, add_comm, ← hπ.norm_map g (π k v - v), map_sub]
    simpa only [dist_eq_norm] using dist_triangle (π g (π k v)) (π g v) v
  exact (List.apply_prod_le_sum_map l (fun g ↦ ‖π g v - v‖) (by simp) hmul).trans
    ((List.sum_le_length_nsmul _ m (by simpa using h)).trans_eq (by simp))

section

variable [CompleteSpace V]

/-- The Riesz representative of an invariant continuous linear functional is fixed by the
unitary action. -/
theorem toDual_symm_mem_invariants (hπ : IsUnitary π) (ℓ : StrongDual 𝕜 V)
    (hℓ : ∀ g v, ℓ (π g v) = ℓ v) : (InnerProductSpace.toDual 𝕜 V).symm ℓ ∈ π.invariants := by
  refine (π.mem_invariants _).2 fun g ↦ ?_
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := 𝕜) (by rw [hπ.norm_map])
  rw [inner_re_symm, InnerProductSpace.toDual_symm_apply, hℓ, ← InnerProductSpace.toDual_symm_apply,
    inner_self_eq_norm_sq]

/-- The adjoint of a unitary action operator is a left inverse. -/
theorem adjoint_comp_self (hπ : IsUnitary π) (g : G) :
    (ContinuousLinearMap.adjoint (π g)).comp (π g) = 1 :=
  (π g).inner_map_map_iff_adjoint_comp_self.mp (hπ g)

end

end IsUnitary

/-- The trivial continuous representation is unitary. -/
theorem isUnitary_trivial :
    IsUnitary (ContRepresentation.trivial 𝕜 G V) := by
  intro _ v w
  simp

end Monoid

section Group

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable {π : ContRepresentation 𝕜 G V}

/-- For a group representation, inner-product preservation is equivalent to every action operator
belonging to Mathlib's unitary submonoid. -/
theorem isUnitary_iff_mem_unitary (π : ContRepresentation 𝕜 G V) :
    IsUnitary π ↔ ∀ g, π g ∈ unitary (V →L[𝕜] V) := by
  constructor
  · intro hπ g
    apply ((Group.isUnit g).map π.toMonoidHom).mem_unitary_of_star_mul_self
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (π g).inner_map_map_iff_adjoint_comp_self.mp (hπ g)
  · intro hπ g v w
    exact (π g).inner_map_map_of_mem_unitary (hπ g) v w

namespace IsUnitary

/-- Every action operator of a unitary group representation belongs to Mathlib's `unitary`
submonoid. -/
theorem mem_unitary (hπ : IsUnitary π) (g : G) :
    π g ∈ unitary (V →L[𝕜] V) :=
  (isUnitary_iff_mem_unitary π).mp hπ g

/-- The adjoint of a unitary action operator is a right inverse. -/
theorem self_comp_adjoint (hπ : IsUnitary π) (g : G) :
    (π g).comp (ContinuousLinearMap.adjoint (π g)) = 1 := by
  rw [← ContinuousLinearMap.mul_def]
  simpa only [ContinuousLinearMap.star_eq_adjoint] using
    Unitary.mul_star_self_of_mem (hπ.mem_unitary g)

omit [CompleteSpace V] in
/-- Moving a unitary action from the first inner-product argument to the second replaces the group
element by its inverse. -/
theorem inner_map_left (hπ : IsUnitary π) (g : G) (v w : V) :
    ⟪π g v, w⟫_𝕜 = ⟪v, π g⁻¹ w⟫_𝕜 := by
  simpa only [ContRepresentation.self_inv_apply] using hπ.inner_map_map g v (π g⁻¹ w)

omit [CompleteSpace V] in
/-- Moving a unitary action from the second inner-product argument to the first replaces the group
element by its inverse. -/
theorem inner_map_right (hπ : IsUnitary π) (g : G) (v w : V) :
    ⟪v, π g w⟫_𝕜 = ⟪π g⁻¹ v, w⟫_𝕜 := by
  simpa only [ContRepresentation.self_inv_apply] using hπ.inner_map_map g (π g⁻¹ v) w

omit [CompleteSpace V] in
/-- The inner product of two translates of vectors by a unitary group representation depends only
on the relative position `g⁻¹ * h` of the group elements. -/
theorem inner_map_inv_mul (hπ : IsUnitary π) (g h : G) (v w : V) :
    ⟪v, π (g⁻¹ * h) w⟫_𝕜 = ⟪π g v, π h w⟫_𝕜 := by
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hπ.inner_map_right,
    inv_inv]

omit [CompleteSpace V] in
/-- An action map of a unitary group representation, as a linear isometric equivalence of the
representation space. Its inverse is the action of the inverse group element. -/
noncomputable def toLinearIsometryEquiv (hπ : IsUnitary π) (g : G) : V ≃ₗᵢ[𝕜] V :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (π g : V →ₗ[𝕜] V), norm_map' := hπ.norm_map g }
    fun v ↦ ⟨π g⁻¹ v, ContRepresentation.self_inv_apply π g v⟩

omit [CompleteSpace V] in
/-- The linear isometric equivalence of a unitary action map applies as that action map. -/
@[simp]
theorem coe_toLinearIsometryEquiv (hπ : IsUnitary π) (g : G) :
    ⇑(hπ.toLinearIsometryEquiv g) = π g :=
  (rfl)

/-- The adjoint of a unitary action operator is the action of the inverse group element. -/
@[simp]
theorem adjoint_eq_inv (hπ : IsUnitary π) (g : G) :
    ContinuousLinearMap.adjoint (π g) = π g⁻¹ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  simpa using hπ.inner_map_left g⁻¹ v w

/-- The operator `star` of a unitary action operator is the action of the inverse group element. -/
@[simp]
theorem star_eq_inv (hπ : IsUnitary π) (g : G) : star (π g) = π g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, hπ.adjoint_eq_inv]

omit [CompleteSpace V] in
/-- The displacement of `a⁻¹ * b` under a unitary representation is the operator-norm distance
between the action operators of `a` and `b`: `‖π (a⁻¹ * b) - 1‖ = ‖π b - π a‖`. -/
theorem norm_map_inv_mul_sub_one (hπ : IsUnitary π) (a b : G) :
    ‖π (a⁻¹ * b) - 1‖ = ‖π b - π a‖ := by
  have h : (hπ.toLinearIsometryEquiv a : V →L[𝕜] V) * (π (a⁻¹ * b) - 1) = π b - π a := by
    ext v
    simp
  rw [← h, ContinuousLinearMap.opNorm_linearIsometryEquiv_mul]

omit [CompleteSpace V] in
/-- The displacement of a unitary representation is symmetric: `‖π x⁻¹ - 1‖ = ‖π x - 1‖`. -/
theorem norm_map_inv_sub_one (hπ : IsUnitary π) (x : G) : ‖π x⁻¹ - 1‖ = ‖π x - 1‖ := by
  simpa [norm_sub_rev] using hπ.norm_map_inv_mul_sub_one x 1

omit [CompleteSpace V] in
/-- The displacement of a unitary representation is invariant under conjugation:
`‖π (g * x * g⁻¹) - 1‖ = ‖π x - 1‖`. -/
theorem norm_map_conj_sub_one (hπ : IsUnitary π) (g x : G) :
    ‖π (g * x * g⁻¹) - 1‖ = ‖π x - 1‖ := by
  have h : (π x - 1) * (hπ.toLinearIsometryEquiv g⁻¹ : V →L[𝕜] V) = π (x * g⁻¹) - π g⁻¹ := by
    ext v
    simp
  rw [← ContinuousLinearMap.opNorm_mul_linearIsometryEquiv (π x - 1) (hπ.toLinearIsometryEquiv g⁻¹),
    h, ← hπ.norm_map_inv_mul_sub_one, inv_inv, mul_assoc]

omit [CompleteSpace V] in
/-- Conjugating a bounded linear operator by a unitary group action preserves the operator-norm
bound on vectors. -/
theorem norm_conj_apply_le (hπ : IsUnitary π) (R : V →L[𝕜] V) (g : G) (v : V) :
    ‖π g (R (π g⁻¹ v))‖ ≤ ‖R‖ * ‖v‖ := by
  rw [hπ.norm_map]
  simpa only [hπ.norm_map] using R.le_opNorm (π g⁻¹ v)

omit [CompleteSpace V] in
/-- A unitary group representation moves a vector by `g⁻¹` exactly as much as by `g`. -/
theorem norm_map_inv_sub (hπ : IsUnitary π) (g : G) (v : V) :
    ‖π g⁻¹ v - v‖ = ‖π g v - v‖ := by
  rw [← hπ.norm_map g, map_sub, π.apply_inv_apply, norm_sub_rev]

end IsUnitary

end Group

end ContRepresentation

namespace ContIntertwiningMap

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}

/-- **The adjoint of an intertwining map between unitary representations** intertwines them in the
reverse direction: the adjoint of each action operator is the action of the inverse element. -/
noncomputable def adjoint (T : ContIntertwiningMap π ρ) (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) :
    ContIntertwiningMap ρ π where
  toContinuousLinearMap := ContinuousLinearMap.adjoint T.toContinuousLinearMap
  isIntertwining' g := by
    simpa only [ContinuousLinearMap.adjoint_comp, hπ.adjoint_eq_inv, hρ.adjoint_eq_inv,
      inv_inv] using (congrArg ContinuousLinearMap.adjoint (T.isIntertwining' g⁻¹)).symm

/-- The underlying operator of the adjoint intertwining map is the adjoint operator. -/
@[simp]
theorem toContinuousLinearMap_adjoint (T : ContIntertwiningMap π ρ) (hπ : π.IsUnitary)
    (hρ : ρ.IsUnitary) :
    (T.adjoint hπ hρ).toContinuousLinearMap = ContinuousLinearMap.adjoint T.toContinuousLinearMap :=
  (rfl)

/-- The adjoint intertwining map applies as the adjoint operator. -/
@[simp]
theorem adjoint_apply (T : ContIntertwiningMap π ρ) (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) (w : W) :
    T.adjoint hπ hρ w = ContinuousLinearMap.adjoint T.toContinuousLinearMap w :=
  (rfl)

/-- Taking the adjoint of an intertwining map twice returns the original map. -/
@[simp]
theorem adjoint_adjoint (T : ContIntertwiningMap π ρ) (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) :
    (T.adjoint hπ hρ).adjoint hρ hπ = T :=
  ext <| ContinuousLinearMap.adjoint_adjoint T.toContinuousLinearMap

/-- The adjoint of a nonzero intertwining map does not vanish on some vector. -/
theorem exists_adjoint_apply_ne_zero {T : ContIntertwiningMap π ρ} (hπ : π.IsUnitary)
    (hρ : ρ.IsUnitary) (hT : T ≠ 0) : ∃ w, T.adjoint hπ hρ w ≠ 0 := by
  by_contra! h
  refine hT ?_
  rw [← T.adjoint_adjoint hπ hρ, show T.adjoint hπ hρ = 0 from DFunLike.ext _ _ h]
  ext v
  simp

end ContIntertwiningMap
