/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
public import TauCeti.RingTheory.QCalculus.Framing.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Tactic.Module
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# Flat `q`-connections over a `q`-framing

Let `E` be a commutative `D`-algebra with a `q`-framing `F` (`TauCeti.QFraming`): coordinates `x_s`,
commuting automorphisms `γ_s` and `q`-derivatives `∇_s f = (γ_s f - f) / ((q - 1) x_s)`. A **flat
`q`-connection** on an `E`-module `M` (`TauCeti.QConnection`) is a family of commuting `D`-linear
operators `∇_s` on `M` with the twisted Leibniz rule
`∇_s (f m) = γ_s f ∇_s m + (∇_s f) m`.

Its **shift operators** `Γ_s = id + (q - 1) x_s ∇_s` (`TauCeti.QConnection.shift`) commute and are
`γ_s`-semilinear, and they are congruent to the identity modulo `(q - 1) x_s`. If `M` is derived
`(q - 1)`-complete (`TauCeti.IsDerivedComplete`), in particular if it is `(q - 1)`-adically
complete, they are invertible. Conversely, if every `(q - 1) x_s` is regular on `M`, a commuting
family of invertible `γ_s`-semilinear operators `Γ_s` congruent to the identity
(`TauCeti.QFraming.IsCongruentShift`) comes from a unique flat `q`-connection, by dividing
`Γ_s - id` by `(q - 1) x_s`. So under both hypotheses, which hold for instance for finite projective
modules over a `(q - 1)`-adically complete ring, flat `q`-connections are the same as such families
of semilinear operators (`TauCeti.QConnection.equivShift`), and a linear map is horizontal for the
`∇_s` exactly when it intertwines the `Γ_s` (`TauCeti.QConnection.map_nabla_iff_map_shift`).

The operators `Γ_s` are those of a module with an action of the lattice of coordinate scalings, that
is of a descent datum along the quotient by the scalings. The congruence is an actual condition on
such a datum: scaling every `Γ_s` by a constant keeps commutation and semilinearity but not the
congruence. The `Γ_s` are automatically continuous for the `(q - 1)`-adic topology, since they are
linear over the coefficient ring `D`, which contains `q - 1`.

## Main definitions

* `TauCeti.QConnection F M`: flat `q`-connections on the `E`-module `M`.
* `TauCeti.QConnection.unit`: the `q`-derivatives, as a flat `q`-connection on `E`.
* `TauCeti.QConnection.shift`, `TauCeti.QConnection.shiftEquiv`: the operators
  `Γ_s = id + (q - 1) x_s ∇_s`, as semilinear maps, and as semilinear automorphisms of a derived
  complete module.
* `TauCeti.QFraming.IsCongruentShift`: commuting families of semilinear automorphisms `Γ_s`
  congruent to the identity modulo `(q - 1) x_s`.
* `TauCeti.QConnection.ofShift`: the flat `q`-connection of such a family.
* `TauCeti.QConnection.equivShift`: the resulting bijection.

## Main results

* `TauCeti.QFraming.isCongruentShift_iff_of_isUnit`: if the coordinates are units, the congruence
  modulo `(q - 1) x_s` is a congruence modulo `q - 1`.
* `TauCeti.QConnection.shift_comm`: the shift operators commute.
* `TauCeti.QConnection.bijective_shift`: they are bijective on a derived complete module.
* `TauCeti.QConnection.ext_shift`: they determine the flat `q`-connection when the
  `(q - 1) x_s` are regular on the module.
* `TauCeti.QConnection.map_nabla_iff_map_shift`: the two notions of horizontal map agree.

## References

* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, Definition 7.3 and Remark 7.4.
-/

public section

noncomputable section

namespace TauCeti

variable {ι D E : Type*} [CommRing D] [CommRing E] [Algebra D E] {q : D}

instance (F : QFraming ι E q) (s : ι) :
    RingHomInvPair (F.gamma s : E →+* E) ((F.gamma s).symm : E →+* E) :=
  RingHomInvPair.of_ringEquiv (F.gamma s : E ≃+* E)

instance (F : QFraming ι E q) (s : ι) :
    RingHomInvPair ((F.gamma s).symm : E →+* E) (F.gamma s : E →+* E) :=
  RingHomInvPair.of_ringEquiv_symm (F.gamma s : E ≃+* E)

/-- A **flat `q`-connection** on a module `M` over a `q`-framed algebra `E`: commuting `D`-linear
operators `∇_s` with the twisted Leibniz rule `∇_s (f m) = γ_s f ∇_s m + (∇_s f) m`. -/
@[ext]
structure QConnection (F : QFraming ι E q) (M : Type*) [AddCommGroup M] [Module D M]
    [Module E M] where
  /-- The operator `∇_s`. -/
  nabla (s : ι) : M →ₗ[D] M
  /-- The twisted Leibniz rule. -/
  nabla_smul (s : ι) (f : E) (m : M) :
    nabla s (f • m) = F.gamma s f • nabla s m + F.qDeriv s f • m
  /-- Flatness: the operators `∇_s` commute. -/
  nabla_comm (s t : ι) (m : M) : nabla s (nabla t m) = nabla t (nabla s m)

variable {F : QFraming ι E q} {M N : Type*} [AddCommGroup M] [Module D M] [Module E M]
  [AddCommGroup N] [Module D N] [Module E N]

variable (F) in
/-- A family of `γ_s`-semilinear automorphisms `Γ_s` of a module over a `q`-framed algebra is a
**congruent family of shifts** if the `Γ_s` commute and each `Γ_s` is congruent to the identity
modulo `(q - 1) x_s`. -/
structure QFraming.IsCongruentShift (Γ : ∀ s, M ≃ₛₗ[(F.gamma s : E →+* E)] M) : Prop where
  /-- The operators `Γ_s` commute. -/
  comm (s t : ι) (m : M) : Γ s (Γ t m) = Γ t (Γ s m)
  /-- `Γ_s` is congruent to the identity modulo `(q - 1) x_s`. -/
  exists_smul_eq (s : ι) (m : M) : ∃ n : M, ((q - 1) • F.coord s) • n = Γ s m - m

/-- If the coordinates are units, congruence modulo `(q - 1) x_s` is congruence modulo `q - 1`. -/
theorem QFraming.isCongruentShift_iff_of_isUnit [IsScalarTower D E M]
    (hu : ∀ s, IsUnit (F.coord s)) {Γ : ∀ s, M ≃ₛₗ[(F.gamma s : E →+* E)] M} :
    F.IsCongruentShift Γ ↔
      (∀ s t m, Γ s (Γ t m) = Γ t (Γ s m)) ∧ ∀ s m, ∃ n : M, (q - 1) • n = Γ s m - m := by
  refine ⟨fun h ↦ ⟨h.comm, fun s m ↦ ?_⟩, fun h ↦ ⟨h.1, fun s m ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := h.exists_smul_eq s m
    exact ⟨F.coord s • n, by rw [← smul_assoc, hn]⟩
  · obtain ⟨n, hn⟩ := h.2 s m
    obtain ⟨u, hu⟩ := hu s
    exact ⟨u⁻¹ • n, by rw [← hu, smul_assoc, ← Units.smul_def, smul_inv_smul, hn]⟩

namespace QConnection

variable (F) in
/-- The **unit** flat `q`-connection: the algebra `E` with its `q`-derivatives. -/
def unit : QConnection F E where
  nabla := F.qDeriv
  nabla_smul s f g := by rw [smul_eq_mul, F.qDeriv_mul, add_comm, smul_eq_mul, smul_eq_mul]
  nabla_comm := F.qDeriv_comm

@[simp]
theorem unit_nabla (s : ι) (f : E) : (unit F).nabla s f = F.qDeriv s f :=
  (rfl)

variable (C : QConnection F M) (C' : QConnection F N)

/-- For `t ≠ s`, the operator `∇_s` commutes with multiplication by `(q - 1) x_t`. -/
theorem nabla_smul_coord_smul_of_ne {s t : ι} (h : t ≠ s) (m : M) :
    C.nabla s (((q - 1) • F.coord t) • m) = ((q - 1) • F.coord t) • C.nabla s m := by
  rw [nabla_smul, map_smul, map_smul, F.gamma_coord_of_ne h, F.qDeriv_coord_of_ne h, smul_zero,
    zero_smul, add_zero]

/-- The **shift operator** `Γ_s = id + (q - 1) x_s ∇_s` of a flat `q`-connection, a
`γ_s`-semilinear endomorphism. -/
def shift (s : ι) : M →ₛₗ[(F.gamma s : E →+* E)] M where
  toFun m := m + ((q - 1) • F.coord s) • C.nabla s m
  map_add' m n := by rw [map_add, smul_add, add_add_add_comm]
  map_smul' f m := by
    -- Substitute `γ_s f = f + (q - 1) x_s ∇_s f` in the coefficients.
    simp only [nabla_smul, RingHom.coe_coe, F.gamma_eq_add s f]
    module

/-- `Γ_s m = m + (q - 1) x_s ∇_s m`. -/
theorem shift_apply (s : ι) (m : M) :
    C.shift s m = m + ((q - 1) • F.coord s) • C.nabla s m :=
  (rfl)

/-- `(q - 1) x_s ∇_s m = Γ_s m - m`. -/
theorem smul_coord_smul_nabla (s : ι) (m : M) :
    ((q - 1) • F.coord s) • C.nabla s m = C.shift s m - m := by
  rw [shift_apply, add_sub_cancel_left]

/-- The shift operators of the unit are the automorphisms `γ_s`. -/
@[simp]
theorem unit_shift (s : ι) (f : E) : (unit F).shift s f = F.gamma s f := by
  rw [shift_apply, unit_nabla, F.gamma_eq_add, smul_eq_mul]

/-- The shift operators commute. -/
theorem shift_comm (s t : ι) (m : M) : C.shift s (C.shift t m) = C.shift t (C.shift s m) := by
  obtain rfl | h := eq_or_ne s t
  · rfl
  simp only [shift_apply, map_add, C.nabla_smul_coord_smul_of_ne h,
    C.nabla_smul_coord_smul_of_ne h.symm, C.nabla_comm s t]
  module

/-- If the coordinate `x_s` is a unit `u`, the modified derivative `u⁻¹ (Γ_s - id)` is
`(q - 1) ∇_s`. -/
theorem inv_smul_shift_sub [IsScalarTower D E M] {s : ι} (u : Eˣ) (hu : u = F.coord s) (m : M) :
    u⁻¹ • (C.shift s m - m) = (q - 1) • C.nabla s m := by
  rw [← smul_coord_smul_nabla, ← hu, inv_smul_eq_iff, Units.smul_def, smul_comm, smul_assoc]

/-- If the `(q - 1) x_s` are regular on the module, a flat `q`-connection is determined by its
shift operators. -/
theorem ext_shift (hM : ∀ s, IsSMulRegular M ((q - 1) • F.coord s)) {C C' : QConnection F M}
    (h : ∀ s m, C.shift s m = C'.shift s m) : C = C' :=
  QConnection.ext <| funext fun s ↦ LinearMap.ext fun m ↦ hM s <| by
    simp only [smul_coord_smul_nabla, h]

/-- **Horizontal maps.** If `(q - 1) x_s` is regular on the target, a linear map intertwines the
operators `∇_s` of two flat `q`-connections exactly when it intertwines their shift operators. -/
theorem map_nabla_iff_map_shift {s : ι} (hN : IsSMulRegular N ((q - 1) • F.coord s))
    (φ : M →ₗ[E] N) :
    (∀ m, φ (C.nabla s m) = C'.nabla s (φ m)) ↔ ∀ m, φ (C.shift s m) = C'.shift s (φ m) := by
  refine forall_congr' fun m ↦ ?_
  rw [shift_apply, shift_apply, map_add, map_smul, add_right_inj, hN.eq_iff]

section Complete

variable [IsScalarTower D E M] (hc : IsDerivedComplete (Ideal.span {q - 1}) M)

include hc in
/-- On a derived `(q - 1)`-complete module the shift operators are bijective. -/
theorem bijective_shift (s : ι) : Function.Bijective (C.shift s) := by
  -- `Γ_s = 1 - (q - 1) W` for the `D`-linear endomorphism `W = -x_s ∇_s`.
  convert hc.bijective_one_sub_smul (Ideal.mem_span_singleton_self _)
    (-(Algebra.lsmul D D M (F.coord s) ∘ₗ C.nabla s)) using 1
  ext m
  simp [shift_apply]

/-- The shift operators of a flat `q`-connection on a derived `(q - 1)`-complete module, as
semilinear automorphisms. -/
def shiftEquiv (s : ι) : M ≃ₛₗ[(F.gamma s : E →+* E)] M :=
  .ofBijective (C.shift s) (C.bijective_shift hc s)

@[simp]
theorem shiftEquiv_apply (s : ι) (m : M) : C.shiftEquiv hc s m = C.shift s m :=
  (rfl)

/-- The shift operators of a flat `q`-connection are a congruent family of shifts. -/
theorem isCongruentShift_shiftEquiv : F.IsCongruentShift (C.shiftEquiv hc) where
  comm := C.shift_comm
  exists_smul_eq s m := ⟨C.nabla s m, C.smul_coord_smul_nabla s m⟩

end Complete

section OfShift

variable [IsScalarTower D E M] (hM : ∀ s, IsSMulRegular M ((q - 1) • F.coord s))
  {Γ : ∀ s, M ≃ₛₗ[(F.gamma s : E →+* E)] M} (hΓ : F.IsCongruentShift Γ)

/-- The operator `(Γ_s - id) / ((q - 1) x_s)` of a congruent family of shifts. -/
private def ofShiftNabla (s : ι) : M →ₗ[D] M :=
  -- `Γ_s` is `D`-linear because `γ_s` fixes the image of `D`.
  let Γs : M →ₗ[D] M := (Γ s).toLinearMap.restrictScalarsₛₗ (τ := .id D) (by simp)
  (Γs - .id).codRestrictOfInjective (Algebra.lsmul D D M ((q - 1) • F.coord s)) (hM s)
    fun m ↦ by simpa [Γs] using hΓ.exists_smul_eq s m

private theorem smul_ofShiftNabla (s : ι) (m : M) :
    ((q - 1) • F.coord s) • ofShiftNabla hM hΓ s m = Γ s m - m := by
  refine (LinearMap.codRestrictOfInjective_comp_apply _
    (Algebra.lsmul D D M ((q - 1) • F.coord s)) _ _ m).trans ?_
  simp

private theorem ofShiftNabla_smul (s : ι) (f : E) (m : M) :
    ofShiftNabla hM hΓ s (f • m) =
      F.gamma s f • ofShiftNabla hM hΓ s m + F.qDeriv s f • m := by
  apply hM s
  -- After multiplication by `(q - 1) x_s` this is
  -- `γ_s f Γ_s m - f m = γ_s f (Γ_s m - m) + (γ_s f - f) m`.
  simp only [smul_add, smul_comm _ (F.gamma s f), smul_ofShiftNabla]
  rw [smul_smul, F.smul_coord_mul_qDeriv, map_smulₛₗ, RingHom.coe_coe]
  module

private theorem ofShiftNabla_comm (s t : ι) (m : M) :
    ofShiftNabla hM hΓ s (ofShiftNabla hM hΓ t m) =
      ofShiftNabla hM hΓ t (ofShiftNabla hM hΓ s m) := by
  obtain rfl | h := eq_or_ne s t
  · rfl
  -- `Γ_s` fixes `(q - 1) x_t`, so `(q - 1) x_t (q - 1) x_s ∇_s ∇_t = (Γ_s - id) (Γ_t - id)`.
  have key {s t : ι} (h : t ≠ s) : ((q - 1) • F.coord t) • ((q - 1) • F.coord s) •
      ofShiftNabla hM hΓ s (ofShiftNabla hM hΓ t m) = Γ s (Γ t m) - Γ s m - (Γ t m - m) := by
    rw [smul_ofShiftNabla, smul_sub, smul_ofShiftNabla, ← map_sub, ← smul_ofShiftNabla hM hΓ t,
      map_smulₛₗ, RingHom.coe_coe, map_smul, F.gamma_coord_of_ne h]
  apply hM s
  apply hM t
  dsimp only
  rw [key h.symm, smul_comm, key h, hΓ.comm s t]
  abel

/-- The flat `q`-connection `∇_s = (Γ_s - id) / ((q - 1) x_s)` of a congruent family of shifts `Γ_s`
on a module on which the `(q - 1) x_s` are regular. It is characterized by its shift operators being
the `Γ_s` (`TauCeti.QConnection.ofShift_shift`, `TauCeti.QConnection.ext_shift`). -/
def ofShift : QConnection F M where
  nabla := ofShiftNabla hM hΓ
  nabla_smul := ofShiftNabla_smul hM hΓ
  nabla_comm := ofShiftNabla_comm hM hΓ

/-- The shift operators of `TauCeti.QConnection.ofShift` are the given operators. -/
@[simp]
theorem ofShift_shift (s : ι) (m : M) : (ofShift hM hΓ).shift s m = Γ s m := by
  rw [shift_apply, ofShift, smul_ofShiftNabla, add_sub_cancel]

variable (hc : IsDerivedComplete (Ideal.span {q - 1}) M)

/-- **Flat `q`-connections as congruent families of shifts.** On a derived `(q - 1)`-complete
module on which every `(q - 1) x_s` is regular, a flat `q`-connection is the same as a commuting
family of `γ_s`-semilinear automorphisms `Γ_s` congruent to the identity modulo `(q - 1) x_s`,
through `Γ_s = id + (q - 1) x_s ∇_s`. -/
def equivShift : QConnection F M ≃
    {Γ : ∀ s, M ≃ₛₗ[(F.gamma s : E →+* E)] M // F.IsCongruentShift Γ} where
  toFun C := ⟨C.shiftEquiv hc, C.isCongruentShift_shiftEquiv hc⟩
  invFun Γ := ofShift hM Γ.property
  left_inv C := ext_shift hM fun s m ↦ by rw [ofShift_shift, shiftEquiv_apply]
  right_inv Γ := Subtype.ext <| funext fun s ↦ LinearEquiv.ext fun m ↦ by
    rw [shiftEquiv_apply, ofShift_shift]

@[simp]
theorem coe_equivShift_apply (s : ι) (m : M) : (equivShift hM hc C).val s m = C.shift s m :=
  (rfl)

@[simp]
theorem equivShift_symm_apply (Γ : {Γ : ∀ s, M ≃ₛₗ[(F.gamma s : E →+* E)] M //
    F.IsCongruentShift Γ}) : (equivShift hM hc).symm Γ = ofShift hM Γ.property :=
  (rfl)

end OfShift

end QConnection

end TauCeti
