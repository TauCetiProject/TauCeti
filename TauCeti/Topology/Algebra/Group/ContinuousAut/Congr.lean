/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Congruence
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup

/-!
# Transport of continuous automorphisms along an isomorphism

An isomorphism `e : G ≃ₜ* H` of topological groups carries continuous automorphisms of `G` to
continuous automorphisms of `H`, by `φ ↦ e ∘ φ ∘ e⁻¹`. This is an isomorphism
`ContinuousAut.congr e : ContinuousAut G ≃ₜ* ContinuousAut H` for the congruence topologies. It
sends inner automorphisms to inner automorphisms, so it descends to an isomorphism
`ContinuousOut.congr e : ContinuousOut G ≃ₜ* ContinuousOut H`.

## Main definitions

* `TauCeti.ContinuousAut.congr`: transport of continuous automorphisms.
* `TauCeti.ContinuousOut.congr`: transport of continuous outer automorphisms.

## Main results

* `TauCeti.ContinuousAut.congr_conj`: transport along `e` sends conjugation by `g` to conjugation by
  `e g`.
-/

public section

namespace TauCeti

variable {G H K : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K]

namespace ContinuousAut

/-- Transport along `e` is continuous for the congruence topologies. -/
private theorem continuous_symm_trans_trans (e : G ≃ₜ* H) :
    Continuous fun φ : ContinuousAut G ↦ ((e.symm.trans φ).trans e : ContinuousAut H) := by
  refine continuous_iff_continuousAt.2 fun φ ↦ (hasBasis_nhds _).tendsto_right_iff.2 fun N hN ↦ ?_
  have hM : IsTopCharacteristic G (N.comap (e : G →* H) e.continuous).toSubgroup := by
    rw [OpenNormalSubgroup.toSubgroup_comap]
    exact hN.comap_equiv e
  filter_upwards [(hasBasis_nhds φ).mem_of_mem hM] with ψ hψ x
  exact QuotientGroup.eq.2 (by simpa using QuotientGroup.eq.1 (hψ (e.symm x)))

/-- An isomorphism `e : G ≃ₜ* H` transports continuous automorphisms of `G` to continuous
automorphisms of `H`, by `φ ↦ e ∘ φ ∘ e⁻¹`. This is an isomorphism of topological groups for the
congruence topologies. -/
def congr (e : G ≃ₜ* H) : ContinuousAut G ≃ₜ* ContinuousAut H where
  toFun φ := (e.symm.trans φ).trans e
  invFun φ := (e.trans φ).trans e.symm
  left_inv φ := ContinuousMulEquiv.ext fun x ↦ by simp
  right_inv φ := ContinuousMulEquiv.ext fun x ↦ by simp
  map_mul' φ ψ := ContinuousMulEquiv.ext fun x ↦ by simp
  continuous_toFun := continuous_symm_trans_trans e
  continuous_invFun := continuous_symm_trans_trans e.symm

@[simp]
theorem congr_apply_apply (e : G ≃ₜ* H) (φ : ContinuousAut G) (x : H) :
    congr e φ x = e (φ (e.symm x)) :=
  (rfl)

@[simp]
theorem congr_refl : congr (ContinuousMulEquiv.refl G) = ContinuousMulEquiv.refl _ :=
  ContinuousMulEquiv.ext fun φ ↦ ContinuousMulEquiv.ext fun x ↦ by
    simp [ContinuousMulEquiv.symm_apply_eq]

@[simp]
theorem congr_symm (e : G ≃ₜ* H) : (congr e).symm = congr e.symm :=
  ContinuousMulEquiv.ext fun φ ↦ (congr e).symm_apply_eq.2 <|
    ContinuousMulEquiv.ext fun x ↦ by simp

@[simp]
theorem congr_trans (e : G ≃ₜ* H) (f : H ≃ₜ* K) :
    congr (e.trans f) = (congr e).trans (congr f) :=
  ContinuousMulEquiv.ext fun φ ↦ ContinuousMulEquiv.ext fun x ↦ by simp

/-- Transport along `e` sends conjugation by `g` to conjugation by `e g`. -/
@[simp]
theorem congr_conj [SeparatelyContinuousMul G] [SeparatelyContinuousMul H] (e : G ≃ₜ* H) (g : G) :
    congr e (conj g) = conj (e g) :=
  ContinuousMulEquiv.ext fun x ↦ by simp

/-- Transport along `e` maps the inner automorphisms of `G` onto those of `H`. -/
theorem map_congr_range_conj [SeparatelyContinuousMul G] [SeparatelyContinuousMul H]
    (e : G ≃ₜ* H) :
    (conj : G →* ContinuousAut G).range.map (congr e).toMulEquiv.toMonoidHom =
      (conj : H →* ContinuousAut H).range := by
  ext φ
  simp only [Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨e g, (congr_conj e g).symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨e.symm h, rfl⟩, (congr_conj e _).trans (by simp)⟩

end ContinuousAut

namespace ContinuousOut

variable [SeparatelyContinuousMul G] [SeparatelyContinuousMul H] [SeparatelyContinuousMul K]

/-- An isomorphism of topological groups induces an isomorphism of their groups of continuous outer
automorphisms, by transporting automorphisms along it. It is a homeomorphism for the quotients of
the congruence topologies. -/
def congr (e : G ≃ₜ* H) : ContinuousOut G ≃ₜ* ContinuousOut H :=
  (ContinuousAut.congr e).quotientCongr _ _ (ContinuousAut.map_congr_range_conj e)

@[simp]
theorem congr_mk (e : G ≃ₜ* H) (φ : ContinuousAut G) :
    congr e (φ : ContinuousOut G) = (ContinuousAut.congr e φ : ContinuousOut H) :=
  ContinuousMulEquiv.quotientCongr_mk _ _ _ _ φ

@[simp]
theorem congr_refl : congr (ContinuousMulEquiv.refl G) = ContinuousMulEquiv.refl _ := by
  ext φ
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective φ
  simp

@[simp]
theorem congr_symm (e : G ≃ₜ* H) : (congr e).symm = congr e.symm := by
  ext φ
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective φ
  rw [congr_mk, ← ContinuousAut.congr_symm]
  exact ContinuousMulEquiv.quotientCongr_symm_mk _ _ _ _ φ

@[simp]
theorem congr_trans (e : G ≃ₜ* H) (f : H ≃ₜ* K) :
    congr (e.trans f) = (congr e).trans (congr f) := by
  ext φ
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective φ
  simp

end ContinuousOut

end TauCeti
