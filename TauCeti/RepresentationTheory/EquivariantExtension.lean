/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Equivariant extension of functions along group homomorphisms modulo a subgroup

Given `i : Γ →* G`, `j : H →* G`, a subgroup `K ≤ G`, a representation `ξ : Representation R Γ W`,
and `f : H → W`, we define `ξ.cosetExtension i j K f : G → W` as the extension by zero of
`(γ, h) ↦ ξ γ (f h)` along `(γ, h) ↦ (i γ * j h : G ⧸ K)`.

Under the overlap compatibility condition
`∀ γ h₁ h₂, (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁`, this is the unique function `G → W`
restricting along `j` to `f` that is left `(Γ, ξ)`-equivariant along `i`, right `K`-invariant, and
supported on `i(Γ) · j(H) · K`. When `K` splits along `β = j ∘ α : A →* G` into a `β`-component and
a centralizer of `β(A)`, right translates by `β a` intertwine with right translates of `f` by `α a`
through a single `R`-linear map `(H → W) →ₗ[R] W`.

## Provenance

Adapted and generalized from `New.GaloisRep.exists_forall_mk_eq_mk_mul_conjAtSplit`,
`New.GaloisRep.apply_eq_apply_of_mk_eq_mk`, and `New.GaloisRep.exists_frame_extension` in
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- Transport of a coset representative `(i γ₀ * j h₀ : G ⧸ K) = x` along right translations by
`β = j ∘ α : A →* G` when every `κ ∈ K` factors as `β c * κ'` with `β c ∈ K` and `κ'` commuting
with the image of `β`. -/
theorem QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute
    {Γ H G A : Type*} [Group Γ] [Group H] [Group G] [Group A]
    {i : Γ →* G} {j : H →* G} {K : Subgroup G} {α : A →* H} {β : A →* G}
    (hαβ : ∀ a : A, j (α a) = β a)
    (hK : ∀ κ ∈ K, ∃ c : A, β c ∈ K ∧ ∀ a : A, Commute (β a) ((β c)⁻¹ * κ))
    {γ₀ : Γ} {h₀ : H} {x : G} (hx : ((i γ₀ * j h₀ : G) : G ⧸ K) = x) :
    ∃ c : A, ∀ (γ : Γ) (a : A),
      ((i (γ * γ₀) * j (h₀ * α (c * a)) : G) : G ⧸ K) = (i γ * (x * β a) : G) := by
  set κ : G := (i γ₀ * j h₀)⁻¹ * x
  have hκ : κ ∈ K := QuotientGroup.eq.mp hx
  obtain ⟨c, hcK, hcomm⟩ := hK κ hκ
  refine ⟨c, fun γ a ↦ QuotientGroup.eq.mpr ?_⟩
  have h_elt : (i (γ * γ₀) * j (h₀ * α (c * a)))⁻¹ * (i γ * (x * β a)) = (β c)⁻¹ * κ := by
    simpa [κ, hαβ, mul_assoc] using (hcomm a).inv_mul_cancel
  exact h_elt.symm ▸ K.mul_mem (K.inv_mem hcK) hκ

namespace Representation

variable {R Γ H G W : Type*} [Semiring R] [Group Γ] [Group H] [Group G]
  [AddCommMonoid W] [Module R W]
  (ξ : Representation R Γ W) (i : Γ →* G) (j : H →* G) (K : Subgroup G) (f : H → W)

/-- Extension by zero of `f : H → W` along `i : Γ →* G` and `j : H →* G` modulo `K ≤ G`,
equivariant for `ξ : Representation R Γ W`. -/
noncomputable def cosetExtension (x : G) : W :=
  Function.extend (fun p : Γ × H ↦ (i p.fst * j p.snd : G ⧸ K))
    (fun p ↦ ξ p.fst (f p.snd)) 0 (x : G ⧸ K)

/-- `cosetExtension` is right `K`-invariant. -/
theorem cosetExtension_mul_right (x : G) {k : G} (hk : k ∈ K) :
    ξ.cosetExtension i j K f (x * k) = ξ.cosetExtension i j K f x := by
  have hmk : ((x * k : G) : G ⧸ K) = x := QuotientGroup.eq.mpr (by simpa using K.inv_mem hk)
  simp [cosetExtension, hmk]

/-- `cosetExtension` vanishes off the union of cosets `i(Γ) · j(H) · K`. -/
theorem cosetExtension_eq_zero_of_not_exists {x : G}
    (hx : ¬∃ (γ : Γ) (h : H), ((i γ * j h : G) : G ⧸ K) = x) :
    ξ.cosetExtension i j K f x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨⟨γ, h⟩, hp⟩ ↦ hx ⟨γ, h, hp⟩

/-- Under overlap compatibility, `cosetExtension` evaluates on `(i γ * j h : G ⧸ K)` to
`ξ γ (f h)`. -/
theorem cosetExtension_eq_of_mk_eq
    (hcompat : ∀ (γ : Γ) (h₁ h₂ : H), (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁)
    {γ : Γ} {h : H} {x : G} (hx : ((i γ * j h : G) : G ⧸ K) = x) :
    ξ.cosetExtension i j K f x = ξ γ (f h) := by
  have hfac : (fun p : Γ × H ↦ ξ p.fst (f p.snd)).FactorsThrough
      (fun p : Γ × H ↦ (i p.fst * j p.snd : G ⧸ K)) := by
    rintro ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ h_eq
    have hmem : (j h₁)⁻¹ * i (γ₁⁻¹ * γ₂) * j h₂ ∈ K := by
      simpa [mul_assoc] using QuotientGroup.eq.mp h_eq
    have hval := congrArg (ξ γ₁) (hcompat (γ₁⁻¹ * γ₂) h₁ h₂ hmem)
    simpa [← mul_apply_eq_comp, ← map_mul] using hval.symm
  rw [cosetExtension, ← hx]
  exact hfac.extend_apply 0 (γ, h)

/-- Under overlap compatibility, `cosetExtension` restricts along `j` to `f`. -/
theorem cosetExtension_apply_map
    (hcompat : ∀ (γ : Γ) (h₁ h₂ : H), (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁) (h : H) :
    ξ.cosetExtension i j K f (j h) = f h := by
  simpa using ξ.cosetExtension_eq_of_mk_eq i j K f hcompat (γ := 1) (h := h) (by simp)

/-- Under overlap compatibility, `cosetExtension` is left `(Γ, ξ)`-equivariant along `i`. -/
theorem cosetExtension_mul_left
    (hcompat : ∀ (γ : Γ) (h₁ h₂ : H), (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁)
    (γ : Γ) (x : G) :
    ξ.cosetExtension i j K f (i γ * x) = ξ γ (ξ.cosetExtension i j K f x) := by
  by_cases hx : ∃ (γ₀ : Γ) (h₀ : H), ((i γ₀ * j h₀ : G) : G ⧸ K) = x
  · obtain ⟨γ₀, h₀, hx₀⟩ := hx
    have hmul : ((i (γ * γ₀) * j h₀ : G) : G ⧸ K) = (i γ * x : G) :=
      QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.eq.mp hx₀)
    rw [ξ.cosetExtension_eq_of_mk_eq i j K f hcompat hmul,
      ξ.cosetExtension_eq_of_mk_eq i j K f hcompat hx₀, map_mul, mul_apply_eq_comp]
  · have hmul : ¬∃ (γ₁ : Γ) (h₁ : H), ((i γ₁ * j h₁ : G) : G ⧸ K) = (i γ * x : G) := by
      rintro ⟨γ₁, h₁, hx₁⟩
      exact hx ⟨γ⁻¹ * γ₁, h₁,
        QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.eq.mp hx₁)⟩
    rw [ξ.cosetExtension_eq_zero_of_not_exists i j K f hmul,
      ξ.cosetExtension_eq_zero_of_not_exists i j K f hx, map_zero]

/-- Under overlap compatibility, `cosetExtension` is nonzero whenever `f ≠ 0`. -/
theorem cosetExtension_ne_zero
    (hcompat : ∀ (γ : Γ) (h₁ h₂ : H), (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁)
    (hf : f ≠ 0) : ξ.cosetExtension i j K f ≠ 0 := by
  intro h0
  exact hf <| funext fun h ↦ by rw [← ξ.cosetExtension_apply_map i j K f hcompat h, h0]; rfl

/-- Uniqueness of the equivariant right-`K`-invariant extension supported on `i(Γ) · j(H) · K`. -/
theorem eq_cosetExtension {φ : G → W}
    (hmap : ∀ h : H, φ (j h) = f h) (hright : ∀ (x : G), ∀ k ∈ K, φ (x * k) = φ x)
    (hleft : ∀ (γ : Γ) (x : G), φ (i γ * x) = ξ γ (φ x))
    (hzero : ∀ x : G, (¬∃ (γ : Γ) (h : H), ((i γ * j h : G) : G ⧸ K) = x) → φ x = 0) :
    φ = ξ.cosetExtension i j K f := by
  have hcompat : ∀ (γ : Γ) (h₁ h₂ : H), (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁ := by
    intro γ h₁ h₂ hk
    rw [← hmap h₂, ← hleft γ (j h₂), ← hmap h₁, ← hright (j h₁) _ hk]
    simp [mul_assoc]
  funext x
  by_cases hx : ∃ (γ : Γ) (h : H), ((i γ * j h : G) : G ⧸ K) = x
  · obtain ⟨γ, h, hmk⟩ := hx
    rw [ξ.cosetExtension_eq_of_mk_eq i j K f hcompat hmk, ← hmap h, ← hleft γ (j h),
      ← hright (i γ * j h) _ (QuotientGroup.eq.mp hmk), mul_inv_cancel_left]
  · rw [hzero x hx, ξ.cosetExtension_eq_zero_of_not_exists i j K f hx]

/-- Local-translation intertwining for `cosetExtension`: under overlap compatibility and a
splitting of `K` along `β = j ∘ α`, right translates by `β a` at `x : G` factor through a single
`R`-linear map `L : (H → W) →ₗ[R] W` applied to the right translates `h ↦ f (h * α a)`. -/
theorem exists_linearMap_cosetExtension_mul_right {A : Type*} [Group A] (α : A →* H) (β : A →* G)
    (hcompat : ∀ (γ : Γ) (h₁ h₂ : H), (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁)
    (hαβ : ∀ a : A, j (α a) = β a)
    (hK : ∀ κ ∈ K, ∃ c : A, β c ∈ K ∧ ∀ a : A, Commute (β a) ((β c)⁻¹ * κ)) (x : G) :
    ∃ L : (H → W) →ₗ[R] W, ∀ (γ : Γ) (a : A),
      ξ.cosetExtension i j K f (i γ * (x * β a)) = ξ γ (L fun h ↦ f (h * α a)) := by
  by_cases hx : ∃ (γ₀ : Γ) (h₀ : H), ((i γ₀ * j h₀ : G) : G ⧸ K) = x
  · obtain ⟨γ₀, h₀, hmk⟩ := hx
    obtain ⟨c, hc⟩ := QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute hαβ hK hmk
    refine ⟨ξ γ₀ ∘ₗ LinearMap.proj (h₀ * α c), fun γ a ↦ ?_⟩
    rw [ξ.cosetExtension_eq_of_mk_eq i j K f hcompat (hc γ a), map_mul, mul_apply_eq_comp,
      LinearMap.comp_apply, LinearMap.proj_apply, map_mul, mul_assoc]
  · refine ⟨0, fun γ a ↦ ?_⟩
    have hnone : ¬∃ (γ₁ : Γ) (h₁ : H), ((i γ₁ * j h₁ : G) : G ⧸ K) = (i γ * (x * β a) : G) := by
      rintro ⟨γ₁, h₁, hmk⟩
      obtain ⟨c, hc⟩ := QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute hαβ hK hmk
      exact hx ⟨γ⁻¹ * γ₁, h₁ * α (c * a⁻¹), (hc γ⁻¹ a⁻¹).trans (by simp [mul_assoc])⟩
    rw [ξ.cosetExtension_eq_zero_of_not_exists i j K f hnone, LinearMap.zero_apply, map_zero]

end Representation
