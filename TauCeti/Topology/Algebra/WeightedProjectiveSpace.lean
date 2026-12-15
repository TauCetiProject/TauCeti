/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Topology.Algebra.Projectivization

/-!
# Weighted projective spaces

Let `K` be a field and `w : ι → ℕ` a family of weights. The units of `K` act on `ι → K` by the
weighted scaling

`c • z = (c ^ w i * z i)_i`

(`TauCeti.weightedScale w c z`), which preserves the nonzero vectors. The *weighted projective
space* `ℙ_w(K)` (`TauCeti.WeightedProjectiveSpace K w`) is the quotient of the nonzero vectors by
this action, with the quotient topology when `K` is a topological field. The definition accepts
any field and any weights, including zero weights, and is then just this orbit quotient. For unit
weights the action is the scalar action, and the quotient is homeomorphic to the projective space
`ℙ K (ι → K)` with its quotient topology
(`TauCeti.WeightedProjectiveSpace.homeomorphProjectivization`).

The classical case is `K = ℂ`, `ι = Fin (n + 1)` and positive weights `w i > 0`: then the quotient
is the weighted projective space `ℙ(w₀, …, wₙ)`, a basic example of a toric orbifold. There a
point whose nonzero coordinates have weights with a common factor `d > 1` is fixed by the `d`-th
roots of unity, so it is an orbifold point. The quotient here records only the topology; finite
stabilizers are not erased from the action, and are recorded separately where they are needed.

## Main definitions

* `TauCeti.weightedScale w c z`: the weighted scaling `(c ^ w i * z i)_i` of `z` by a unit `c`.
* `TauCeti.WeightedProjectiveSpace K w`: the quotient of the nonzero vectors of `ι → K` by the
  weighted scaling.
* `TauCeti.WeightedProjectiveSpace.mk w z hz`: the class `[z]` of a nonzero vector `z`.
* `TauCeti.WeightedProjectiveSpace.lift`: the descent of a function on the nonzero vectors which
  is invariant under the weighted scaling.
* `TauCeti.WeightedProjectiveSpace.homeomorphProjectivization`: for unit weights, the
  homeomorphism `[z] ↦ [z]` onto the projective space `ℙ K (ι → K)`.

## Main results

* `TauCeti.WeightedProjectiveSpace.mk_eq_mk_iff`: two nonzero vectors have the same class exactly
  when one is a weighted scaling of the other.
* `TauCeti.WeightedProjectiveSpace.isQuotientMap_mk'`,
  `TauCeti.WeightedProjectiveSpace.continuous_mk`: the projection from the nonzero vectors is a
  quotient map.
* `TauCeti.WeightedProjectiveSpace.continuous_lift`: a continuous invariant function descends to a
  continuous function.

## References

* I. Dolgachev, *Weighted projective varieties*, in *Group Actions and Vector Fields*,
  Lecture Notes in Mathematics 956, Springer, 1982, pp. 34–71, Section 1.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 9.
-/

public section

namespace TauCeti

variable {K ι : Type*} [Field K] (w : ι → ℕ)

/-! ### The weighted scaling -/

/-- The weighted scaling `(c ^ w i * z i)_i` of a vector `z : ι → K` by a unit `c` of `K`. -/
def weightedScale (c : Kˣ) (z : ι → K) : ι → K :=
  fun i ↦ (c : K) ^ w i * z i

@[simp]
theorem weightedScale_apply (c : Kˣ) (z : ι → K) (i : ι) :
    weightedScale w c z i = (c : K) ^ w i * z i :=
  (rfl)

@[simp]
theorem weightedScale_one (z : ι → K) : weightedScale w 1 z = z := by
  ext i
  simp

theorem weightedScale_mul (c c' : Kˣ) (z : ι → K) :
    weightedScale w (c * c') z = weightedScale w c (weightedScale w c' z) := by
  ext i
  simp [mul_pow, mul_assoc]

@[simp]
theorem weightedScale_inv_weightedScale (c : Kˣ) (z : ι → K) :
    weightedScale w c⁻¹ (weightedScale w c z) = z := by
  rw [← weightedScale_mul, inv_mul_cancel, weightedScale_one]

/-- The weighted scaling of a vector vanishes exactly when the vector does. -/
@[simp]
theorem weightedScale_eq_zero_iff {c : Kˣ} {z : ι → K} : weightedScale w c z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext i; simp [h]⟩
  rw [← weightedScale_inv_weightedScale w c z, h]
  ext i
  simp

theorem weightedScale_ne_zero {c : Kˣ} {z : ι → K} (hz : z ≠ 0) : weightedScale w c z ≠ 0 :=
  (weightedScale_eq_zero_iff w).not.2 hz

/-- For unit weights, the weighted scaling is the scalar action. -/
theorem weightedScale_of_forall_eq_one (hw : ∀ i, w i = 1) (c : Kˣ) (z : ι → K) :
    weightedScale w c z = (c : K) • z := by
  ext i
  simp [hw, smul_eq_mul]

/-! ### The weighted projective space -/

variable (K) in
/-- Two nonzero vectors are related when one is a weighted scaling of the other. -/
def WeightedProjectiveSpace.setoid : Setoid {z : ι → K // z ≠ 0} where
  r z z' := ∃ c : Kˣ, weightedScale w c z' = z
  iseqv :=
    { refl z := ⟨1, weightedScale_one w z.val⟩
      symm := by
        rintro z z' ⟨c, hc⟩
        exact ⟨c⁻¹, by rw [← hc, weightedScale_inv_weightedScale]⟩
      trans := by
        rintro z z' z'' ⟨c, hc⟩ ⟨c', hc'⟩
        exact ⟨c * c', by rw [weightedScale_mul, hc', hc]⟩ }

variable (K) in
/-- The weighted projective space `ℙ_w(K)`: the quotient of the nonzero vectors of `ι → K` by
the weighted scaling `c • z = (c ^ w i * z i)_i` of the units of `K`. -/
def WeightedProjectiveSpace : Type _ :=
  Quotient (WeightedProjectiveSpace.setoid K w)

namespace WeightedProjectiveSpace

/-- The class `[z]` of a nonzero vector `z` in the weighted projective space. -/
def mk (z : ι → K) (hz : z ≠ 0) : WeightedProjectiveSpace K w :=
  Quotient.mk _ ⟨z, hz⟩

/-- The projection from the nonzero vectors onto the weighted projective space. -/
def mk' : {z : ι → K // z ≠ 0} → WeightedProjectiveSpace K w :=
  Quotient.mk _

@[simp]
theorem mk'_eq_mk (z : {z : ι → K // z ≠ 0}) : mk' w z = mk w z.val z.property :=
  (rfl)

theorem mk'_surjective : Function.Surjective (mk' (K := K) w) :=
  Quotient.mk_surjective

/-- To prove a property of every point of the weighted projective space, it suffices to prove it
on the class of every nonzero vector. -/
@[elab_as_elim]
protected theorem inductionOn {motive : WeightedProjectiveSpace K w → Prop}
    (p : WeightedProjectiveSpace K w) (h : ∀ z hz, motive (mk w z hz)) : motive p :=
  Quotient.inductionOn p fun z ↦ h z.val z.property

/-- Two nonzero vectors have the same class exactly when one is a weighted scaling of the other.
-/
theorem mk_eq_mk_iff {z z' : ι → K} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    mk w z hz = mk w z' hz' ↔ ∃ c : Kˣ, weightedScale w c z' = z :=
  Quotient.eq

/-- A weighted scaling does not change the class of a vector. -/
@[simp]
theorem mk_weightedScale (c : Kˣ) {z : ι → K} (hz : z ≠ 0) :
    mk w (weightedScale w c z) (weightedScale_ne_zero w hz) = mk w z hz :=
  (mk_eq_mk_iff w _ hz).2 ⟨c, rfl⟩

/-- A function on the nonzero vectors that is invariant under the weighted scaling descends to the
weighted projective space. -/
def lift {β : Type*} (f : {z : ι → K // z ≠ 0} → β)
    (hf : ∀ (c : Kˣ) (z : {z : ι → K // z ≠ 0}),
      f ⟨weightedScale w c z, weightedScale_ne_zero w z.property⟩ = f z) :
    WeightedProjectiveSpace K w → β :=
  Quotient.lift f fun _ z ⟨c, hc⟩ ↦ by
    rw [← hf c z]
    exact congrArg f (Subtype.ext hc.symm)

@[simp]
theorem lift_mk {β : Type*} (f : {z : ι → K // z ≠ 0} → β)
    (hf : ∀ (c : Kˣ) (z : {z : ι → K // z ≠ 0}),
      f ⟨weightedScale w c z, weightedScale_ne_zero w z.property⟩ = f z)
    (z : ι → K) (hz : z ≠ 0) :
    lift w f hf (mk w z hz) = f ⟨z, hz⟩ :=
  (rfl)

/-! ### The quotient topology -/

variable [TopologicalSpace K]

/-- The quotient topology on the weighted projective space, coinduced by
`TauCeti.WeightedProjectiveSpace.mk'`. -/
instance instTopologicalSpace : TopologicalSpace (WeightedProjectiveSpace K w) :=
  inferInstanceAs (TopologicalSpace (Quotient (WeightedProjectiveSpace.setoid K w)))

theorem isQuotientMap_mk' : Topology.IsQuotientMap (mk' (K := K) w) :=
  isQuotientMap_quotient_mk'

@[fun_prop]
theorem continuous_mk' : Continuous (mk' (K := K) w) :=
  continuous_quotient_mk'

/-- The class `[f x]` is continuous in `x` as long as the vector `f x` stays nonzero. -/
@[fun_prop]
theorem continuous_mk {α : Type*} [TopologicalSpace α] {f : α → ι → K} (hf : Continuous f)
    (hf₀ : ∀ x, f x ≠ 0) : Continuous fun x ↦ mk w (f x) (hf₀ x) :=
  (continuous_mk' w).comp (hf.subtype_mk hf₀)

/-- A continuous function on the nonzero vectors that is invariant under the weighted scaling
descends to a continuous function on the weighted projective space. -/
theorem continuous_lift {β : Type*} [TopologicalSpace β] {f : {z : ι → K // z ≠ 0} → β}
    (hf : ∀ (c : Kˣ) (z : {z : ι → K // z ≠ 0}),
      f ⟨weightedScale w c z, weightedScale_ne_zero w z.property⟩ = f z)
    (hc : Continuous f) : Continuous (lift w f hf) :=
  (isQuotientMap_mk' w).continuous_iff.2 hc

/-! ### Unit weights -/

open scoped LinearAlgebra.Projectivization

/-- **Unit weights give projective space.** For unit weights the weighted scaling is the scalar
action, so the weighted projective space is homeomorphic to the projective space `ℙ K (ι → K)` by
`[z] ↦ [z]`. -/
def homeomorphProjectivization (hw : ∀ i, w i = 1) :
    WeightedProjectiveSpace K w ≃ₜ ℙ K (ι → K) where
  toFun := lift w (Projectivization.mk' K) fun c z ↦ by
    simp only [Projectivization.mk'_eq_mk]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ z.property).2
      ⟨c, (weightedScale_of_forall_eq_one w hw c z.val).symm⟩
  invFun := Projectivization.lift (mk' w) fun z z' t h ↦ by
    have ht : t ≠ 0 := by
      rintro rfl
      exact z.property (by simpa using h)
    simp only [mk'_eq_mk]
    exact (mk_eq_mk_iff w _ z'.property).2
      ⟨Units.mk0 t ht, (weightedScale_of_forall_eq_one w hw _ _).trans h.symm⟩
  left_inv p := by
    induction p using WeightedProjectiveSpace.inductionOn with | h z hz =>
    simp only [lift_mk, Projectivization.mk'_eq_mk, Projectivization.lift_mk, mk'_eq_mk]
  right_inv p := by
    induction p using Projectivization.ind with | h z hz =>
    simp only [Projectivization.lift_mk, mk'_eq_mk, lift_mk, Projectivization.mk'_eq_mk]
  continuous_toFun := continuous_lift w _ Projectivization.continuous_mk'
  continuous_invFun := Projectivization.continuous_iff.2 (continuous_mk' w)

@[simp]
theorem homeomorphProjectivization_mk (hw : ∀ i, w i = 1) {z : ι → K} (hz : z ≠ 0) :
    homeomorphProjectivization w hw (mk w z hz) = Projectivization.mk K z hz := by
  simp only [homeomorphProjectivization, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, lift_mk,
    Projectivization.mk'_eq_mk]

@[simp]
theorem homeomorphProjectivization_symm_mk (hw : ∀ i, w i = 1) {z : ι → K} (hz : z ≠ 0) :
    (homeomorphProjectivization w hw).symm (Projectivization.mk K z hz) = mk w z hz :=
  (homeomorphProjectivization w hw).symm_apply_eq.2 (homeomorphProjectivization_mk w hw hz).symm

end WeightedProjectiveSpace

end TauCeti
