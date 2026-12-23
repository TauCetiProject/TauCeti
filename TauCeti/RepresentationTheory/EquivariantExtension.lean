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
import TauCeti.GroupTheory.Coset.Transport

/-!
# Equivariant extension of functions along a group homomorphism modulo a subgroup

Given `i : Γ →* G`, an arbitrary map `j : ι → G`, a subgroup `K ≤ G`, a representation
`ξ : Representation R Γ W`, and `f : ι → W`, we define `ξ.cosetExtension i j K f : G → W` as the
extension by zero of `(γ, h) ↦ ξ γ (f h)` along `(γ, h) ↦ (i γ * j h : G ⧸ K)`.

Under the overlap compatibility condition `ξ.CosetCompatible i j K f`
(`∀ γ h₁ h₂, (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁`), this is the unique function `G → W`
restricting along `j` to `f` that is left `(Γ, ξ)`-equivariant along `i`, right `K`-invariant, and
supported on `i(Γ) · j(ι) · K`. When `j : H →* G` is a monoid homomorphism and `K` splits along
`β = j ∘ α : A →* G` into a `β`-component and a centralizer of `β(A)`, right translates by `β a`
intertwine with right translates of `f` by `α a` through a single `R`-linear map
`(H → W) →ₗ[R] W`.

## Provenance

Adapted and generalized from `New.GaloisRep.apply_eq_apply_of_mk_eq_mk` and
`New.GaloisRep.exists_frame_extension` in `src/Lib/GaloisRep/Main/SeedRepresentation.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Representation

variable {R Γ G W : Type*} [Semiring R] [Group Γ] [Group G]
  [AddCommMonoid W] [Module R W]
  (ξ : Representation R Γ W) (i : Γ →* G)

section

variable {ι : Type*} (j : ι → G) (K : Subgroup G)

/-- Overlap compatibility for extending `f : ι → W` along `i : Γ →* G` and `j : ι → G` modulo
`K ≤ G` equivariantly for `ξ : Representation R Γ W`. -/
def CosetCompatible (f : ι → W) : Prop :=
  ∀ (γ : Γ) (h₁ h₂ : ι), (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁

/-- Unfolding characterization of `CosetCompatible`. -/
theorem cosetCompatible_iff (f : ι → W) :
    ξ.CosetCompatible i j K f ↔
      ∀ (γ : Γ) (h₁ h₂ : ι), (j h₁)⁻¹ * i γ * j h₂ ∈ K → ξ γ (f h₂) = f h₁ :=
  Iff.rfl

/-- Any function `φ : G → W` restricting along `j` to `f` that is left `(Γ, ξ)`-equivariant along
`i` and right `K`-invariant satisfies `CosetCompatible`. -/
theorem cosetCompatible_of_forall (f : ι → W) {φ : G → W}
    (hmap : ∀ h : ι, φ (j h) = f h) (hright : ∀ (x : G), ∀ k ∈ K, φ (x * k) = φ x)
    (hleft : ∀ (γ : Γ) (x : G), φ (i γ * x) = ξ γ (φ x)) :
    ξ.CosetCompatible i j K f := by
  intro γ h₁ h₂ hk
  calc ξ γ (f h₂)
    _ = φ (i γ * j h₂) := by rw [← hmap h₂, ← hleft]
    _ = φ (j h₁ * ((j h₁)⁻¹ * i γ * j h₂)) := by simp [mul_assoc]
    _ = f h₁ := by rw [hright _ _ hk, hmap]

/-- Overlap compatibility ensures `(γ, h) ↦ ξ γ (f h)` factors through
`(γ, h) ↦ (i γ * j h : G ⧸ K)`. -/
theorem CosetCompatible.factorsThrough {ξ : Representation R Γ W} {i : Γ →* G} {j : ι → G}
    {K : Subgroup G} {f : ι → W} (hcompat : ξ.CosetCompatible i j K f) :
    (fun p : Γ × ι ↦ ξ p.fst (f p.snd)).FactorsThrough
      (fun p : Γ × ι ↦ (i p.fst * j p.snd : G ⧸ K)) := by
  rintro ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ h_eq
  have hmem : (j h₁)⁻¹ * i (γ₁⁻¹ * γ₂) * j h₂ ∈ K := by
    simpa [mul_assoc] using QuotientGroup.eq.mp h_eq
  have hval := congrArg (ξ γ₁) (hcompat (γ₁⁻¹ * γ₂) h₁ h₂ hmem)
  simpa [← mul_apply_eq_comp, ← map_mul] using hval.symm

/-- Extension by zero of `(γ, h) ↦ ξ γ (f h)` along `(γ, h) ↦ (i γ * j h : G ⧸ K)` using chosen
coset preimages. Under `ξ.CosetCompatible i j K f`, this restricts along `j` to `f` and is left
`(Γ, ξ)`-equivariant along `i`. -/
noncomputable def cosetExtension (f : ι → W) (x : G) : W :=
  Function.extend (fun p : Γ × ι ↦ (i p.fst * j p.snd : G ⧸ K))
    (fun p ↦ ξ p.fst (f p.snd)) 0 (x : G ⧸ K)

/-- `cosetExtension` of the zero function is zero. -/
@[simp]
theorem cosetExtension_zero (x : G) :
    ξ.cosetExtension i j K 0 x = 0 := by
  simp only [cosetExtension, Pi.zero_apply, map_zero]
  exact congrFun (Function.extend_zero _) _

/-- `cosetExtension` is additive in `f`. -/
@[simp]
theorem cosetExtension_add (f g : ι → W) (x : G) :
    ξ.cosetExtension i j K (f + g) x =
      ξ.cosetExtension i j K f x + ξ.cosetExtension i j K g x := by
  simpa [cosetExtension, Pi.add_def, map_add] using
    congrFun (Function.extend_add (fun p : Γ × ι ↦ (i p.fst * j p.snd : G ⧸ K))
      (fun p ↦ ξ p.fst (f p.snd)) (fun p ↦ ξ p.fst (g p.snd)) 0 0) (x : G ⧸ K)

/-- `cosetExtension` is `R`-homogeneous in `f`. -/
@[simp]
theorem cosetExtension_smul (r : R) (f : ι → W) (x : G) :
    ξ.cosetExtension i j K (r • f) x = r • ξ.cosetExtension i j K f x := by
  simpa [cosetExtension, Pi.smul_def, map_smul] using
    congrFun (Function.extend_smul r (fun p : Γ × ι ↦ (i p.fst * j p.snd : G ⧸ K))
      (fun p ↦ ξ p.fst (f p.snd)) 0) (x : G ⧸ K)

/-- `cosetExtension` is right `K`-invariant. -/
@[simp]
theorem cosetExtension_mul_right (f : ι → W) (x : G) {k : G} (hk : k ∈ K) :
    ξ.cosetExtension i j K f (x * k) = ξ.cosetExtension i j K f x := by
  simp [cosetExtension, QuotientGroup.mk_mul_of_mem x hk]

/-- `cosetExtension` vanishes off the union of cosets `i(Γ) · j(ι) · K`. -/
theorem cosetExtension_eq_zero_of_not_exists (f : ι → W) {x : G}
    (hx : ¬∃ (γ : Γ) (h : ι), ((i γ * j h : G) : G ⧸ K) = x) :
    ξ.cosetExtension i j K f x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨⟨γ, h⟩, hp⟩ ↦ hx ⟨γ, h, hp⟩

/-- Every value of `cosetExtension` is `0` or of the form `ξ γ (f h)`, without any compatibility
assumption. -/
theorem cosetExtension_eq_zero_or_exists (f : ι → W) (x : G) :
    ξ.cosetExtension i j K f x = 0 ∨
      ∃ (γ : Γ) (h : ι), ξ.cosetExtension i j K f x = ξ γ (f h) := by
  classical
  rw [cosetExtension, Function.extend_def]
  split_ifs
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl rfl

/-- Under overlap compatibility, `cosetExtension` evaluates on `(i γ * j h : G ⧸ K)` to
`ξ γ (f h)`. -/
theorem cosetExtension_eq_of_mk_eq (f : ι → W) (hcompat : ξ.CosetCompatible i j K f)
    {γ : Γ} {h : ι} {x : G} (hx : ((i γ * j h : G) : G ⧸ K) = x) :
    ξ.cosetExtension i j K f x = ξ γ (f h) := by
  rw [cosetExtension, ← hx]
  exact hcompat.factorsThrough.extend_apply 0 (γ, h)

/-- Under overlap compatibility, `cosetExtension` evaluates on `i γ * j h` to `ξ γ (f h)`. -/
@[simp]
theorem cosetExtension_mul_map (f : ι → W) (hcompat : ξ.CosetCompatible i j K f) (γ : Γ) (h : ι) :
    ξ.cosetExtension i j K f (i γ * j h) = ξ γ (f h) :=
  ξ.cosetExtension_eq_of_mk_eq i j K f hcompat rfl

/-- Under overlap compatibility, `cosetExtension` restricts along `j` to `f`. -/
@[simp]
theorem cosetExtension_apply_map (f : ι → W) (hcompat : ξ.CosetCompatible i j K f) (h : ι) :
    ξ.cosetExtension i j K f (j h) = f h := by
  simpa using ξ.cosetExtension_mul_map i j K f hcompat 1 h

/-- Under overlap compatibility, `cosetExtension` is left `(Γ, ξ)`-equivariant along `i`. -/
@[simp]
theorem cosetExtension_mul_left (f : ι → W) (hcompat : ξ.CosetCompatible i j K f) (γ : Γ) (x : G) :
    ξ.cosetExtension i j K f (i γ * x) = ξ γ (ξ.cosetExtension i j K f x) := by
  by_cases hx : ∃ (γ₀ : Γ) (h₀ : ι), ((i γ₀ * j h₀ : G) : G ⧸ K) = x
  · obtain ⟨γ₀, h₀, hx₀⟩ := hx
    have hmul : ((i (γ * γ₀) * j h₀ : G) : G ⧸ K) = (i γ * x : G) := by
      simpa [mul_assoc] using (QuotientGroup.mk_mul_left_cancel_iff (a := i γ)).mpr hx₀
    rw [ξ.cosetExtension_eq_of_mk_eq i j K f hcompat hmul,
      ξ.cosetExtension_eq_of_mk_eq i j K f hcompat hx₀]
    simp [map_mul]
  · have hmul :=
      (QuotientGroup.exists_mk_mul_eq_mul_left_iff (i := i) (j := j) (K := K) γ x).not.mpr hx
    rw [ξ.cosetExtension_eq_zero_of_not_exists i j K f hmul,
      ξ.cosetExtension_eq_zero_of_not_exists i j K f hx, map_zero]

/-- Under overlap compatibility, `cosetExtension` is nonzero whenever `f ≠ 0`. -/
theorem cosetExtension_ne_zero (f : ι → W) (hcompat : ξ.CosetCompatible i j K f) (hf : f ≠ 0) :
    ξ.cosetExtension i j K f ≠ 0 := by
  intro h0
  exact hf <| funext fun h ↦ by
    simpa [h0] using (ξ.cosetExtension_apply_map i j K f hcompat h).symm

/-- Uniqueness of the equivariant right-`K`-invariant extension supported on `i(Γ) · j(ι) · K`. -/
theorem eq_cosetExtension (f : ι → W) {φ : G → W}
    (hmap : ∀ h : ι, φ (j h) = f h) (hright : ∀ (x : G), ∀ k ∈ K, φ (x * k) = φ x)
    (hleft : ∀ (γ : Γ) (x : G), φ (i γ * x) = ξ γ (φ x))
    (hzero : ∀ x : G, (¬∃ (γ : Γ) (h : ι), ((i γ * j h : G) : G ⧸ K) = x) → φ x = 0) :
    φ = ξ.cosetExtension i j K f := by
  have hcompat := ξ.cosetCompatible_of_forall i j K f hmap hright hleft
  funext x
  by_cases hx : ∃ (γ : Γ) (h : ι), ((i γ * j h : G) : G ⧸ K) = x
  · obtain ⟨γ, h, hmk⟩ := hx
    calc φ x
      _ = φ (i γ * j h * ((i γ * j h)⁻¹ * x)) := by simp [mul_assoc]
      _ = φ (i γ * j h) := hright _ _ (QuotientGroup.eq.mp hmk)
      _ = ξ γ (f h) := by rw [hleft, hmap]
      _ = ξ.cosetExtension i j K f x := (ξ.cosetExtension_eq_of_mk_eq i j K f hcompat hmk).symm
  · rw [hzero x hx, ξ.cosetExtension_eq_zero_of_not_exists i j K f hx]

end

/-- Local-translation intertwining for `cosetExtension`: under overlap compatibility and a
splitting of `K` along `β = j ∘ α`, right translates by `β a` at `x : G` factor through a single
`R`-linear map `L : (H → W) →ₗ[R] W` applied to the right translates `h ↦ f (h * α a)`. -/
theorem exists_linearMap_cosetExtension_mul_right {H A : Type*} [Monoid H] [Group A]
    (j : H →* G) (K : Subgroup G) (f : H → W) (α : A →* H) (β : A →* G)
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
