/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Representations by transvections

An additive character, written as `χ : G →* Multiplicative k`, gives the representation
`σ (x, y) = (x + y * (χ σ).toAdd, y)`. For a nontrivial character its invariant space is the
first coordinate line and has dimension one. This supplies the character-independent linear
algebra for tame monodromy.

More generally, an additive homomorphism `a` from a group `G` to a module `H` gives the
representation `TauCeti.transvectionRep k a` of `G` on `H × k`, by the transvections
`(v, t) ↦ (v + t • a γ, t)`, valued in linear automorphisms. For `H = k` it is the transvection
representation above. It is unipotent, it is an extension of the trivial representation `k` by
the trivial representation `H`, and it splits exactly when `a = 0`. When `a ≠ 0` and `H` is
torsion-free it has infinite image. If an automorphism `α` of `G` is matched by a linear
automorphism `β` of `H` with `a ∘ α = β ∘ a`, conjugation by `β × 1` carries `transvectionRep a`
to `transvectionRep a ∘ α`.

## Main results

* `TauCeti.transvectionRep_comp_eq_conj`: matched automorphisms act on `transvectionRep a` by
  conjugation.
* `TauCeti.exists_transvectionRep_fixed_iff`: an invariant complement to `H` exists only for
  `a = 0`.
* `TauCeti.infinite_range_transvectionRep`: infinite image when `a ≠ 0` and `H` is torsion-free.
-/

public section

noncomputable section

namespace MonoidHom

variable {k G : Type*}

section CommSemiring

variable [CommSemiring k] [Monoid G] (χ : G →* Multiplicative k)

/-- The two-dimensional transvection representation attached to an additive character. -/
def transvectionRepresentation : Representation k G (k × k) where
  toFun σ := LinearMap.transvection (LinearMap.snd _ _ _) ((χ σ).toAdd, 0)
  map_one' := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp [LinearMap.transvection.apply]
  map_mul' σ τ := by
    rw [Module.End.mul_eq_comp, LinearMap.transvection.comp_of_left_eq (by simp)]
    congr 1
    simp

/-- The coordinate formula for the representation attached to a character. -/
@[simp]
theorem transvectionRepresentation_apply (σ : G) (v : k × k) :
    transvectionRepresentation χ σ v = (v.1 + v.2 * (χ σ).toAdd, v.2) := by
  rcases v with ⟨x, y⟩
  simp [transvectionRepresentation, LinearMap.transvection.apply, smul_eq_mul]

/-- The transvection representation is trivial exactly when its character is trivial. -/
@[simp]
theorem transvectionRepresentation_eq_one_iff : transvectionRepresentation χ = 1 ↔ χ = 1 := by
  constructor
  · intro h
    ext σ
    have hv := congrArg (fun ρ : Representation k G (k × k) ↦ (ρ σ (0, 1)).1) h
    simpa using hv
  · rintro rfl
    apply MonoidHom.ext
    intro σ
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp

end CommSemiring

section CommRing

variable [CommRing k] [NoZeroDivisors k] [Group G] (χ : G →* Multiplicative k)

/-- For a nontrivial character, fixed vectors have vanishing second coordinate. -/
theorem mem_invariants_transvectionRepresentation_iff (hχ : χ ≠ 1) (v : k × k) :
    v ∈ (transvectionRepresentation χ).invariants ↔ v.2 = 0 := by
  constructor
  · intro hv
    obtain ⟨σ, hσ⟩ := DFunLike.ne_iff.mp hχ
    have hnonzero : (χ σ).toAdd ≠ 0 := by simpa using hσ
    have h := congrArg Prod.fst (hv σ)
    simp only [transvectionRepresentation_apply] at h
    exact (mul_eq_zero.mp (add_eq_left.mp h)).resolve_right hnonzero
  · intro hv σ
    apply Prod.ext <;> simp [hv]

/-- The invariant space for a nontrivial character is the first coordinate line. -/
@[simp]
theorem invariants_transvectionRepresentation (hχ : χ ≠ 1) :
    (transvectionRepresentation χ).invariants = LinearMap.ker (LinearMap.snd k k k) := by
  ext v
  simp [mem_invariants_transvectionRepresentation_iff χ hχ]

end CommRing

section Field

variable [Field k] [Group G] (χ : G →* Multiplicative k)

/-- A nontrivial character gives a one-dimensional invariant space. -/
theorem finrank_invariants_transvectionRepresentation (hχ : χ ≠ 1) :
    Module.finrank k (transvectionRepresentation χ).invariants = 1 := by
  rw [invariants_transvectionRepresentation χ hχ, LinearMap.ker_snd,
    LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]

end Field

end MonoidHom

namespace TauCeti

section TransvectionRep

variable {k H G : Type*} [Ring k] [AddCommGroup H] [Module k H] [Group G]
  (a : G →* Multiplicative H)

variable (k) in
/-- **The transvection representation** `γ ↦ ((v, t) ↦ (v + t • a γ, t))` of an additive
homomorphism `a` from `G` to `H`: the transvection of `H × k` for the second coordinate and the
vector `(a γ, 0)`. -/
def transvectionRep : G →* ((H × k) ≃ₗ[k] (H × k)) where
  toFun γ := LinearEquiv.transvection (f := LinearMap.snd k H k)
    (v := (Multiplicative.toAdd (a γ), 0)) (LinearMap.snd_apply _)
  map_one' := by simp [LinearEquiv.one_eq_refl]
  map_mul' x y := by
    rw [LinearEquiv.mul_eq_trans, LinearEquiv.transvection.trans_of_left_eq
      (LinearMap.snd_apply _) (LinearMap.snd_apply _) (by simp)]
    congr 2 <;> simp

@[simp]
theorem transvectionRep_apply (γ : G) (p : H × k) :
    transvectionRep k a γ p = (p.1 + p.2 • Multiplicative.toAdd (a γ), p.2) := by
  ext <;> simp [transvectionRep, LinearMap.transvection.apply]

@[simp]
theorem transvectionRep_symm_apply (γ : G) (p : H × k) :
    (transvectionRep k a γ).symm p = (p.1 - p.2 • Multiplicative.toAdd (a γ), p.2) := by
  rw [LinearEquiv.symm_apply_eq]
  ext <;> simp

/-- The transvection representation is unipotent: `(transvectionRep a γ - 1) ^ 2 = 0`. -/
theorem transvectionRep_sub_one_sq (γ : G) :
    ((transvectionRep k a γ : Module.End k (H × k)) - 1) ^ 2 = 0 := by
  ext p <;> simp [sq]

/-- If `β` matches the automorphism `α` of `G` on `H`, conjugation by `β × 1` carries
`transvectionRep a` to `transvectionRep a ∘ α`. -/
theorem transvectionRep_comp_eq_conj (α : MulAut G) (β : H ≃ₗ[k] H)
    (hβ : ∀ γ, Multiplicative.toAdd (a (α γ)) = β (Multiplicative.toAdd (a γ))) :
    (transvectionRep k a).comp α.toMonoidHom =
      (MulAut.conj (β.prodCongr (LinearEquiv.refl k k))).toMonoidHom.comp
        (transvectionRep k a) := by
  ext1 γ
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [eq_mul_inv_iff_mul_eq]
  ext p <;> simp [LinearEquiv.mul_eq_trans, hβ]

/-- **The transvection representation splits only when `a = 0`**: a vector `(v₀, 1)` spanning an
invariant complement to `H` exists exactly when `a` vanishes. -/
theorem exists_transvectionRep_fixed_iff :
    (∃ v₀ : H, ∀ γ, transvectionRep k a γ (v₀, 1) = (v₀, 1)) ↔ a = 1 := by
  constructor
  · rintro ⟨v₀, hv₀⟩
    ext γ
    simpa using congrArg Prod.fst (hv₀ γ)
  · rintro rfl
    exact ⟨0, fun γ ↦ by simp⟩

/-- For a torsion-free `H`, the transvection representation of a nonzero `a` has infinite image. -/
theorem infinite_range_transvectionRep [Module.IsTorsionFree ℤ H] (ha : a ≠ 1) :
    (Set.range (transvectionRep k a)).Infinite := by
  obtain ⟨γ, hγ⟩ : ∃ γ, a γ ≠ 1 := not_forall.mp fun h ↦ ha (MonoidHom.ext h)
  have hx : Multiplicative.toAdd (a γ) ≠ 0 := fun h0 ↦ hγ (by
    simpa using congrArg Multiplicative.ofAdd h0)
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ ↦ transvectionRep k a (γ ^ n))
    (fun m n hmn ↦ ?_) fun n ↦ Set.mem_range_self _
  have h : (transvectionRep k a (γ ^ m) (0, 1)).1 = (transvectionRep k a (γ ^ n) (0, 1)).1 := by
    simp only at hmn
    rw [hmn]
  rw [transvectionRep_apply, transvectionRep_apply] at h
  simp only [zero_add, one_smul, map_zpow, toAdd_zpow] at h
  have h' : (m - n) • Multiplicative.toAdd (a γ) = 0 := by
    simpa [sub_smul, sub_eq_zero] using h
  by_contra hmn'
  exact hx ((isRegular_iff_ne_zero.2 (sub_ne_zero.2 hmn')).smul_eq_zero_iff_right.1 h')

end TransvectionRep

/-- For `H = k` and a character `χ`, the transvection representation is the transvection
representation `MonoidHom.transvectionRepresentation χ`, valued in endomorphisms. -/
theorem coe_transvectionRep_eq_transvectionRepresentation {k G : Type*} [CommRing k] [Group G]
    (χ : G →* Multiplicative k) (σ : G) :
    (transvectionRep k χ σ : Module.End k (k × k)) = χ.transvectionRepresentation σ := by
  ext <;> simp [smul_eq_mul]

end TauCeti
