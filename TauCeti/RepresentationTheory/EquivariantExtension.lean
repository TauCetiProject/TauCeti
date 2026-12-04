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

Under the overlap compatibility condition `ξ.CosetCompatible i j K f`
(`∀ γ h₁ h₂, (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁`), this is the unique function `G → W`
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

/-- Transport of a coset representative `(y : G ⧸ K) = x` along right translations by
`β : A →* G` when every `κ ∈ K` factors as `β c * κ'` with `β c ∈ K` and `κ'` commuting with the
image of `β`. -/
theorem QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute
    {G A : Type*} [Group G] [Group A] {K : Subgroup G} {β : A →* G}
    (hK : ∀ κ ∈ K, ∃ c : A, β c ∈ K ∧ ∀ a : A, Commute (β a) ((β c)⁻¹ * κ))
    {y x : G} (hx : (y : G ⧸ K) = x) :
    ∃ c : A, ∀ a : A, ((y * β (c * a) : G) : G ⧸ K) = (x * β a : G) := by
  set κ : G := y⁻¹ * x
  have hκ : κ ∈ K := QuotientGroup.eq.mp hx
  obtain ⟨c, hcK, hcomm⟩ := hK κ hκ
  refine ⟨c, fun a ↦ QuotientGroup.eq.mpr ?_⟩
  have h_elt : (y * β (c * a))⁻¹ * (x * β a) = (β c)⁻¹ * κ := by
    simpa [κ, mul_assoc] using (hcomm a).inv_mul_cancel
  exact h_elt.symm ▸ K.mul_mem (K.inv_mem hcK) hκ

/-- Left multiplication by `i γ` preserves membership in the union of cosets `i(Γ) · j(ι) · K`. -/
theorem QuotientGroup.exists_mk_mul_eq_mul_left_iff
    {Γ ι G : Type*} [Group Γ] [Group G] {i : Γ →* G} {j : ι → G} {K : Subgroup G}
    (γ : Γ) (x : G) :
    (∃ (γ₁ : Γ) (h₁ : ι), ((i γ₁ * j h₁ : G) : G ⧸ K) = (i γ * x : G)) ↔
      ∃ (γ₀ : Γ) (h₀ : ι), ((i γ₀ * j h₀ : G) : G ⧸ K) = x := by
  constructor
  · rintro ⟨γ₁, h₁, hx⟩
    exact ⟨γ⁻¹ * γ₁, h₁, QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.eq.mp hx)⟩
  · rintro ⟨γ₀, h₀, hx⟩
    exact ⟨γ * γ₀, h₀, QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.eq.mp hx)⟩

namespace Representation

variable {R Γ H G W : Type*} [Semiring R] [Group Γ] [Group H] [Group G]
  [AddCommMonoid W] [Module R W]
  (ξ : Representation R Γ W) (i : Γ →* G) (j : H →* G) (K : Subgroup G) (f : H → W)

/-- Overlap compatibility for extending `f : H → W` along `i : Γ →* G` and `j : H →* G` modulo
`K ≤ G` equivariantly for `ξ : Representation R Γ W`. -/
def CosetCompatible : Prop :=
  ∀ (γ : Γ) (h₁ h₂ : H), (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁

/-- Any function `φ : G → W` restricting along `j` to `f` that is left `(Γ, ξ)`-equivariant along
`i` and right `K`-invariant satisfies `CosetCompatible`. -/
theorem cosetCompatible_of_forall {φ : G → W}
    (hmap : ∀ h : H, φ (j h) = f h) (hright : ∀ (x : G), ∀ k ∈ K, φ (x * k) = φ x)
    (hleft : ∀ (γ : Γ) (x : G), φ (i γ * x) = ξ γ (φ x)) :
    ξ.CosetCompatible i j K f := by
  intro γ h₁ h₂ hk
  calc ξ γ (f h₂)
    _ = φ (i γ * j h₂) := by rw [← hmap h₂, ← hleft]
    _ = φ (j h₁ * ((j h₁)⁻¹ * i γ * j h₂)) := by simp [mul_assoc]
    _ = f h₁ := by rw [hright _ _ hk, hmap]

/-- Extension by zero of `f : H → W` along `i : Γ →* G` and `j : H →* G` modulo `K ≤ G`,
equivariant for `ξ : Representation R Γ W`. -/
noncomputable def cosetExtension (x : G) : W :=
  Function.extend (fun p : Γ × H ↦ (i p.fst * j p.snd : G ⧸ K))
    (fun p ↦ ξ p.fst (f p.snd)) 0 (x : G ⧸ K)

/-- `cosetExtension` is right `K`-invariant. -/
@[simp]
theorem cosetExtension_mul_right (x : G) {k : G} (hk : k ∈ K) :
    ξ.cosetExtension i j K f (x * k) = ξ.cosetExtension i j K f x := by
  simp [cosetExtension, QuotientGroup.mk_mul_of_mem x hk]

/-- `cosetExtension` vanishes off the union of cosets `i(Γ) · j(H) · K`. -/
theorem cosetExtension_eq_zero_of_not_exists {x : G}
    (hx : ¬∃ (γ : Γ) (h : H), ((i γ * j h : G) : G ⧸ K) = x) :
    ξ.cosetExtension i j K f x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨⟨γ, h⟩, hp⟩ ↦ hx ⟨γ, h, hp⟩

/-- Under overlap compatibility, `cosetExtension` evaluates on `(i γ * j h : G ⧸ K)` to
`ξ γ (f h)`. -/
theorem cosetExtension_eq_of_mk_eq (hcompat : ξ.CosetCompatible i j K f)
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

/-- Under overlap compatibility, `cosetExtension` evaluates on `i γ * j h` to `ξ γ (f h)`. -/
theorem cosetExtension_mul_map (hcompat : ξ.CosetCompatible i j K f) (γ : Γ) (h : H) :
    ξ.cosetExtension i j K f (i γ * j h) = ξ γ (f h) :=
  ξ.cosetExtension_eq_of_mk_eq i j K f hcompat rfl

/-- Under overlap compatibility, `cosetExtension` restricts along `j` to `f`. -/
theorem cosetExtension_apply_map (hcompat : ξ.CosetCompatible i j K f) (h : H) :
    ξ.cosetExtension i j K f (j h) = f h := by
  simpa using ξ.cosetExtension_mul_map i j K f hcompat 1 h

/-- Under overlap compatibility, `cosetExtension` is left `(Γ, ξ)`-equivariant along `i`. -/
theorem cosetExtension_mul_left (hcompat : ξ.CosetCompatible i j K f) (γ : Γ) (x : G) :
    ξ.cosetExtension i j K f (i γ * x) = ξ γ (ξ.cosetExtension i j K f x) := by
  by_cases hx : ∃ (γ₀ : Γ) (h₀ : H), ((i γ₀ * j h₀ : G) : G ⧸ K) = x
  · obtain ⟨γ₀, h₀, hx₀⟩ := hx
    have hmul : ((i (γ * γ₀) * j h₀ : G) : G ⧸ K) = (i γ * x : G) :=
      QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.eq.mp hx₀)
    rw [ξ.cosetExtension_eq_of_mk_eq i j K f hcompat hmul,
      ξ.cosetExtension_eq_of_mk_eq i j K f hcompat hx₀]
    simp [map_mul]
  · have hmul :=
      (QuotientGroup.exists_mk_mul_eq_mul_left_iff (i := i) (j := j) (K := K) γ x).not.mpr hx
    rw [ξ.cosetExtension_eq_zero_of_not_exists i j K f hmul,
      ξ.cosetExtension_eq_zero_of_not_exists i j K f hx, map_zero]

/-- Under overlap compatibility, `cosetExtension` is nonzero whenever `f ≠ 0`. -/
theorem cosetExtension_ne_zero (hcompat : ξ.CosetCompatible i j K f) (hf : f ≠ 0) :
    ξ.cosetExtension i j K f ≠ 0 := by
  intro h0
  exact hf <| funext fun h ↦ by
    simpa [h0] using (ξ.cosetExtension_apply_map i j K f hcompat h).symm

/-- Uniqueness of the equivariant right-`K`-invariant extension supported on `i(Γ) · j(H) · K`. -/
theorem eq_cosetExtension {φ : G → W}
    (hmap : ∀ h : H, φ (j h) = f h) (hright : ∀ (x : G), ∀ k ∈ K, φ (x * k) = φ x)
    (hleft : ∀ (γ : Γ) (x : G), φ (i γ * x) = ξ γ (φ x))
    (hzero : ∀ x : G, (¬∃ (γ : Γ) (h : H), ((i γ * j h : G) : G ⧸ K) = x) → φ x = 0) :
    φ = ξ.cosetExtension i j K f := by
  have hcompat := ξ.cosetCompatible_of_forall i j K f hmap hright hleft
  funext x
  by_cases hx : ∃ (γ : Γ) (h : H), ((i γ * j h : G) : G ⧸ K) = x
  · obtain ⟨γ, h, hmk⟩ := hx
    calc φ x
      _ = φ (i γ * j h * ((i γ * j h)⁻¹ * x)) := by simp [mul_assoc]
      _ = φ (i γ * j h) := hright _ _ (QuotientGroup.eq.mp hmk)
      _ = ξ γ (f h) := by rw [hleft, hmap]
      _ = ξ.cosetExtension i j K f x := (ξ.cosetExtension_eq_of_mk_eq i j K f hcompat hmk).symm
  · rw [hzero x hx, ξ.cosetExtension_eq_zero_of_not_exists i j K f hx]

/-- Local-translation intertwining for `cosetExtension`: under overlap compatibility and a
splitting of `K` along `β = j ∘ α`, right translates by `β a` at `x : G` factor through a single
`R`-linear map `L : (H → W) →ₗ[R] W` applied to the right translates `h ↦ f (h * α a)`. -/
theorem exists_linearMap_cosetExtension_mul_right {A : Type*} [Group A] (α : A →* H) (β : A →* G)
    (hcompat : ξ.CosetCompatible i j K f) (hαβ : ∀ a : A, j (α a) = β a)
    (hK : ∀ κ ∈ K, ∃ c : A, β c ∈ K ∧ ∀ a : A, Commute (β a) ((β c)⁻¹ * κ)) (x : G) :
    ∃ L : (H → W) →ₗ[R] W, ∀ (γ : Γ) (a : A),
      ξ.cosetExtension i j K f (i γ * (x * β a)) = ξ γ (L fun h ↦ f (h * α a)) := by
  by_cases hx : ∃ (γ₀ : Γ) (h₀ : H), ((i γ₀ * j h₀ : G) : G ⧸ K) = x
  · obtain ⟨γ₀, h₀, hmk⟩ := hx
    obtain ⟨c, hc⟩ := QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute hK hmk
    refine ⟨ξ γ₀ ∘ₗ LinearMap.proj (h₀ * α c), fun γ a ↦ ?_⟩
    rw [ξ.cosetExtension_mul_left i j K f hcompat]
    have hmk' : ((i γ₀ * j (h₀ * α (c * a)) : G) : G ⧸ K) = (x * β a : G) := by
      simpa [hαβ, mul_assoc] using hc a
    rw [ξ.cosetExtension_eq_of_mk_eq i j K f hcompat hmk']
    simp [map_mul, mul_assoc]
  · refine ⟨0, fun γ a ↦ ?_⟩
    rw [ξ.cosetExtension_mul_left i j K f hcompat]
    have hnone : ¬∃ (γ₁ : Γ) (h₁ : H), ((i γ₁ * j h₁ : G) : G ⧸ K) = (x * β a : G) := by
      rintro ⟨γ₁, h₁, hmk⟩
      obtain ⟨c, hc⟩ := QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute hK hmk
      exact hx ⟨γ₁, h₁ * α (c * a⁻¹), by simpa [hαβ, mul_assoc] using hc a⁻¹⟩
    rw [ξ.cosetExtension_eq_zero_of_not_exists i j K f hnone, LinearMap.zero_apply, map_zero]

end Representation
