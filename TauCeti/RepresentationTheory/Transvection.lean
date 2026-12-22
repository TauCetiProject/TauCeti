/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Representations by transvections

An additive homomorphism `a` from a monoid `G` to a `k`-module `H`, written as
`a : G →* Multiplicative H`, gives the transvection representation
`MonoidHom.transvectionRepresentation k a` of `G` on `H × k`,
`σ (v, t) = (v + t • (a σ).toAdd, t)`. It is unipotent, it is an extension of the trivial
representation `k` by the trivial representation `H`, and it splits exactly when `a = 0`. For a
nonzero `a` and an `H` without `k`-torsion (`Module.IsTorsionFree k H` over a domain `k`) its
invariant space is `H × 0`; for `H = k` this is the one-dimensional invariant line used by tame
monodromy.

For a group `G`, `MonoidHom.transvectionLinearEquiv k a` is the same representation valued in
linear automorphisms. When `a ≠ 0` and `H` is `ℤ`-torsion-free it has infinite image. If an
automorphism `α` of `G` is matched by a linear automorphism `β` of `H` with `a ∘ α = β ∘ a`,
conjugation by `β × 1` carries `transvectionLinearEquiv k a` to
`transvectionLinearEquiv k a ∘ α`.

## Main results

* `MonoidHom.invariants_transvectionRepresentation`: for nonzero `a` the invariants are `H × 0`.
* `MonoidHom.transvectionLinearEquiv_comp_eq_conj`: matched automorphisms act on
  `transvectionLinearEquiv k a` by conjugation.
* `MonoidHom.exists_transvectionLinearEquiv_fixed_iff`: an invariant complement to `H` exists only
  for `a = 0`.
* `MonoidHom.infinite_range_transvectionLinearEquiv`: infinite image when `a ≠ 0` and `H` is
  `ℤ`-torsion-free.
-/

public section

noncomputable section

namespace MonoidHom

variable {k H G : Type*}

section CommSemiring

variable [CommSemiring k] [AddCommMonoid H] [Module k H] [Monoid G] (a : G →* Multiplicative H)

variable (k) in
/-- **The transvection representation** `σ (v, t) = (v + t • (a σ).toAdd, t)` of `G` on `H × k`
attached to an additive homomorphism `a` from `G` to `H`: the transvection of `H × k` for the
second coordinate and the vector `((a σ).toAdd, 0)`. -/
def transvectionRepresentation : Representation k G (H × k) where
  toFun σ := LinearMap.transvection (LinearMap.snd k H k) ((a σ).toAdd, 0)
  map_one' := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp [LinearMap.transvection.apply]
  map_mul' σ τ := by
    rw [Module.End.mul_eq_comp, LinearMap.transvection.comp_of_left_eq (by simp)]
    congr 1
    simp

/-- The coordinate formula for the transvection representation. -/
@[simp]
theorem transvectionRepresentation_apply (σ : G) (v : H × k) :
    transvectionRepresentation k a σ v = (v.1 + v.2 • (a σ).toAdd, v.2) := by
  rcases v with ⟨x, y⟩
  simp [transvectionRepresentation, LinearMap.transvection.apply]

/-- The transvection representation is trivial exactly when `a` is trivial. -/
@[simp]
theorem transvectionRepresentation_eq_one_iff : transvectionRepresentation k a = 1 ↔ a = 1 := by
  constructor
  · intro h
    ext σ
    have hv := congrArg (fun ρ : Representation k G (H × k) ↦ (ρ σ (0, 1)).1) h
    simpa using hv
  · rintro rfl
    apply MonoidHom.ext
    intro σ
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp

end CommSemiring

section CommRing

variable [CommRing k] [AddCommGroup H] [Module k H]

/-- The transvection representation is unipotent: each `transvectionRepresentation k a σ - 1`
squares to zero. -/
theorem transvectionRepresentation_sub_one_sq_eq_zero [Monoid G] (a : G →* Multiplicative H)
    (σ : G) :
    (transvectionRepresentation k a σ - 1) ^ 2 = 0 := by
  ext p <;> simp [sq]

variable [Group G] (a : G →* Multiplicative H) [IsDomain k] [Module.IsTorsionFree k H]

/-- For nonzero `a`, fixed vectors have vanishing second coordinate. -/
theorem mem_invariants_transvectionRepresentation_iff (ha : a ≠ 1) (v : H × k) :
    v ∈ (transvectionRepresentation k a).invariants ↔ v.2 = 0 := by
  constructor
  · intro hv
    obtain ⟨σ, hσ⟩ := DFunLike.ne_iff.mp ha
    have hnonzero : (a σ).toAdd ≠ 0 := by simpa using hσ
    have h := congrArg Prod.fst (hv σ)
    simp only [transvectionRepresentation_apply] at h
    exact (smul_eq_zero.mp (add_eq_left.mp h)).resolve_right hnonzero
  · intro hv σ
    apply Prod.ext <;> simp [hv]

/-- The invariant space for nonzero `a` is the first coordinate summand `H × 0`. -/
@[simp]
theorem invariants_transvectionRepresentation (ha : a ≠ 1) :
    (transvectionRepresentation k a).invariants = LinearMap.ker (LinearMap.snd k H k) := by
  ext v
  simp [mem_invariants_transvectionRepresentation_iff a ha]

end CommRing

section Field

variable [Field k] [AddCommGroup H] [Module k H] [Group G] (a : G →* Multiplicative H)

/-- For nonzero `a`, the invariant space has the dimension of `H`. -/
theorem finrank_invariants_transvectionRepresentation (ha : a ≠ 1) :
    Module.finrank k (transvectionRepresentation k a).invariants = Module.finrank k H := by
  rw [invariants_transvectionRepresentation a ha, LinearMap.ker_snd, ← LinearMap.range_inl,
    LinearMap.finrank_range_of_inj LinearMap.inl_injective]

end Field

section TransvectionLinearEquiv

variable [CommRing k] [AddCommGroup H] [Module k H] [Group G] (a : G →* Multiplicative H)

variable (k) in
/-- **The transvection representation** `γ ↦ ((v, t) ↦ (v + t • a γ, t))` of a group `G` on
`H × k`, valued in linear automorphisms: `MonoidHom.transvectionRepresentation k a` viewed as a
homomorphism into the general linear group. -/
def transvectionLinearEquiv : G →* ((H × k) ≃ₗ[k] (H × k)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k (H × k)).toMonoidHom.comp
    (transvectionRepresentation k a).asGroupHom

/-- The underlying endomorphisms of `transvectionLinearEquiv k a` are those of
`MonoidHom.transvectionRepresentation k a`. -/
@[simp]
theorem coe_transvectionLinearEquiv (γ : G) :
    (transvectionLinearEquiv k a γ : Module.End k (H × k)) =
      transvectionRepresentation k a γ := by
  simp [transvectionLinearEquiv, Representation.asGroupHom_apply]

@[simp]
theorem transvectionLinearEquiv_apply (γ : G) (p : H × k) :
    transvectionLinearEquiv k a γ p = (p.1 + p.2 • Multiplicative.toAdd (a γ), p.2) :=
  (LinearMap.congr_fun (coe_transvectionLinearEquiv a γ) p).trans
    (transvectionRepresentation_apply a γ p)

@[simp]
theorem transvectionLinearEquiv_symm_apply (γ : G) (p : H × k) :
    (transvectionLinearEquiv k a γ).symm p = (p.1 - p.2 • Multiplicative.toAdd (a γ), p.2) := by
  rw [LinearEquiv.symm_apply_eq]
  ext <;> simp

/-- If `β` matches the automorphism `α` of `G` on `H`, conjugation by `β × 1` carries
`transvectionLinearEquiv k a` to `transvectionLinearEquiv k a ∘ α`. -/
theorem transvectionLinearEquiv_comp_eq_conj (α : MulAut G) (β : H ≃ₗ[k] H)
    (hβ : ∀ γ, Multiplicative.toAdd (a (α γ)) = β (Multiplicative.toAdd (a γ))) :
    (transvectionLinearEquiv k a).comp α.toMonoidHom =
      (MulAut.conj (β.prodCongr (LinearEquiv.refl k k))).toMonoidHom.comp
        (transvectionLinearEquiv k a) := by
  ext1 γ
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [eq_mul_inv_iff_mul_eq]
  ext p <;> simp [LinearEquiv.mul_eq_trans, hβ]

/-- **The transvection representation splits only when `a = 0`**: a vector `(v₀, 1)` spanning an
invariant complement to `H` exists exactly when `a` vanishes. -/
theorem exists_transvectionLinearEquiv_fixed_iff :
    (∃ v₀ : H, ∀ γ, transvectionLinearEquiv k a γ (v₀, 1) = (v₀, 1)) ↔ a = 1 := by
  constructor
  · rintro ⟨v₀, hv₀⟩
    ext γ
    simpa using congrArg Prod.fst (hv₀ γ)
  · rintro rfl
    exact ⟨0, fun γ ↦ by simp⟩

/-- For a `ℤ`-torsion-free `H`, the transvection representation of a nonzero `a` has infinite
image. -/
theorem infinite_range_transvectionLinearEquiv [Module.IsTorsionFree ℤ H] (ha : a ≠ 1) :
    (Set.range (transvectionLinearEquiv k a)).Infinite := by
  obtain ⟨γ, hγ⟩ : ∃ γ, a γ ≠ 1 := not_forall.mp fun h ↦ ha (MonoidHom.ext h)
  have hx : Multiplicative.toAdd (a γ) ≠ 0 := fun h0 ↦ hγ (by
    simpa using congrArg Multiplicative.ofAdd h0)
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℤ ↦ transvectionLinearEquiv k a (γ ^ n))
    (fun m n hmn ↦ ?_) fun n ↦ Set.mem_range_self _
  have h : (transvectionLinearEquiv k a (γ ^ m) (0, 1)).1 =
      (transvectionLinearEquiv k a (γ ^ n) (0, 1)).1 := by
    simp only at hmn
    rw [hmn]
  rw [transvectionLinearEquiv_apply, transvectionLinearEquiv_apply] at h
  simp only [zero_add, one_smul, map_zpow, toAdd_zpow] at h
  exact smul_left_injective ℤ hx h

end TransvectionLinearEquiv

end MonoidHom
