/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.RepresentationTheory.BaseChange.Coinvariants
import TauCeti.RepresentationTheory.LinearCharacter.BaseChange
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Smooth.Coinvariants

/-!
# Exponents of a Jacquet module

Let `N` be a normal subgroup of a group `P`, let `φ : A → P` be a homomorphism, and let `ρ` be a
representation of `P` on `V` over a commutative ring `k`. The unnormalised Jacquet module is the
space of coinvariants `V_N`, on which `A` acts through `φ`. A character `χ : A → kˣ` is a
*Jacquet exponent* of `ρ` when `A` acts by `χ` on some nonzero vector of `V_N`. The main case is a
parabolic subgroup `P` of a `p`-adic group with unipotent radical `N`, and `φ` the inclusion of the
split centre of a Levi factor. For an admissible representation of finite length over an
algebraically closed field the Jacquet module is a finite sum of generalised eigenspaces of `A`,
each of which contains an eigenvector, so these are the characters of `A` on the irreducible
subquotients of `V_N`. Over a smaller field `V_N` can be nonzero without having any exponent. No
normalisation by the square root of the modulus character is made, so that the definition makes
sense over every ring.

Exponents are compatible with extension of scalars. A character `χ` with values in a field `k` is an
exponent of `ρ` exactly when it is one of `L ⊗ ρ`, for every nonzero commutative `k`-algebra `L`.
Over an algebraically closed field `k`, the exponents of `L ⊗ ρ` for a domain `L` over `k` are
exactly the exponents of `ρ`, with their values mapped to `L`.

## Main definitions

* `Representation.IsJacquetExponent ρ N φ χ`: `A` acts through `χ` on a nonzero vector of `V_N`.

## Main results

* `Representation.isJacquetExponent_iff_exists_notMem_ker`: the condition in terms of vectors of
  `V`.
* `Representation.isJacquetExponent_iff_eq_of_ker_eq`: if `A` acts through a character on a nonzero
  torsion-free Jacquet module over a domain, this character is the only exponent.
* `Representation.IsJacquetExponent.apply_eq`: over a field, an element of `A` acting on `V` by a
  scalar has that scalar as its value under every exponent.
* `Representation.isJacquetExponent_iff_of_semiconj`: transport of exponents along an isomorphism of
  the groups and of the spaces.
* `Representation.IsJacquetExponent.isSmoothCharacter`: the exponents of a smooth representation
  over a field are smooth characters, if `φ` is continuous.
* `Representation.isJacquetExponent_baseChange_comp_iff`: a free extension of scalars preserves and
  reflects the exponents with values in the base ring.
* `Representation.isJacquetExponent_baseChange_iff`: the exponents of a scalar extension of a
  representation over an algebraically closed field.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.3 and §4.4.
-/

public section

open TauCeti

namespace Representation

section Ring

variable {k P A V W : Type*} [CommRing k] [Group P] [Monoid A] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : Representation k P V) (N : Subgroup P) [N.Normal]
  (φ : A →* P) (χ : A →* kˣ)

/-- A character `χ` of `A` is a **Jacquet exponent** of a representation `ρ` of `P`, for a normal
subgroup `N` of `P` and a homomorphism `φ : A → P`, if `A` acts through `χ` on some nonzero vector
of the unnormalised Jacquet module `V_N`. -/
def IsJacquetExponent : Prop :=
  charEigenspace ((ρ.toCoinvariants N).comp φ) χ ≠ ⊥

/-- Unfolding of `Representation.IsJacquetExponent`. -/
theorem isJacquetExponent_def : ρ.IsJacquetExponent N φ χ ↔
    charEigenspace ((ρ.toCoinvariants N).comp φ) χ ≠ ⊥ :=
  Iff.rfl

variable {ρ N φ χ}

/-- A character is a Jacquet exponent when some vector `v` with nonzero image in `V_N` satisfies
`ρ (φ a) v ≡ χ a • v` modulo the kernel `V(N)` of the projection `V → V_N`. -/
theorem isJacquetExponent_iff_exists_notMem_ker : ρ.IsJacquetExponent N φ χ ↔
    ∃ v ∉ Coinvariants.ker (ρ.comp N.subtype),
      ∀ a, ρ (φ a) v - (χ a : k) • v ∈ Coinvariants.ker (ρ.comp N.subtype) := by
  simp only [isJacquetExponent_def, Submodule.ne_bot_iff, mem_charEigenspace_iff,
    (Coinvariants.mk_surjective _).exists, MonoidHom.comp_apply, toCoinvariants_mk, ← map_smul,
    Coinvariants.mk_eq_iff, ne_eq, Coinvariants.mk_eq_zero, and_comm]

/-- **Transport of Jacquet exponents.** Let `e : P ≃* P'` carry `N` to `N'` and `φ` to `φ'`, and let
`T : V ≃ W` be a linear equivalence with `T (ρ p v) = σ (e p) (T v)`. Then `ρ` and `σ` have the same
Jacquet exponents. -/
theorem isJacquetExponent_iff_of_semiconj {P' : Type*} [Group P'] {σ : Representation k P' W}
    {N' : Subgroup P'} [N'.Normal] {φ' : A →* P'} (e : P ≃* P') (hN : ∀ p, e p ∈ N' ↔ p ∈ N)
    (hφ : ∀ a, e (φ a) = φ' a) (T : V ≃ₗ[k] W) (hT : ∀ p v, T (ρ p v) = σ (e p) (T v)) :
    IsJacquetExponent σ N' φ' χ ↔ IsJacquetExponent ρ N φ χ := by
  have hmem (v : V) : T v ∈ Coinvariants.ker (σ.comp N'.subtype) ↔
      v ∈ Coinvariants.ker (ρ.comp N.subtype) := by
    refine ⟨fun h ↦ ?_, fun h ↦ coinvariantsKer_map_le (ρ := ρ.comp N.subtype)
      (ρ' := σ.comp N'.subtype) (fun n ↦ ⟨e n, (hN _).2 n.property⟩) T.toLinearMap
      (fun n v ↦ hT n v) (Submodule.mem_map_of_mem h)⟩
    simpa using coinvariantsKer_map_le (ρ := σ.comp N'.subtype) (ρ' := ρ.comp N.subtype)
      (fun n ↦ ⟨e.symm n, (hN _).1 (by simp)⟩) T.symm.toLinearMap
      (fun n w ↦ T.injective (by simp [hT])) (Submodule.mem_map_of_mem h)
  simp only [isJacquetExponent_iff_exists_notMem_ker, T.surjective.exists, ← hφ, ← hT, ← map_smul,
    ← map_sub, hmem]

/-- Equivalent representations have the same Jacquet exponents. -/
theorem Equiv.isJacquetExponent_iff {σ : Representation k P W} (e : ρ.Equiv σ) :
    IsJacquetExponent ρ N φ χ ↔ IsJacquetExponent σ N φ χ :=
  (isJacquetExponent_iff_of_semiconj (.refl P) (fun _ ↦ .rfl) (fun _ ↦ rfl) e.toLinearEquiv
    fun p v ↦ IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap p v).symm

/-- If `N` acts trivially on `V ≠ 0` and `A` acts on `V` through a character `χ`, then `χ` is a
Jacquet exponent. -/
theorem isJacquetExponent_of_apply_eq_smul [Nontrivial V] [IsTrivial (ρ.comp N.subtype)]
    (h : ∀ a v, ρ (φ a) v = (χ a : k) • v) : IsJacquetExponent ρ N φ χ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact isJacquetExponent_iff_exists_notMem_ker.2
    ⟨v, by simpa [coinvariantsKer_eq_bot] using hv, fun a ↦ by simp [h]⟩

/-- **Jacquet modules with scalar action.** Let `f : V → W` be a nonzero linear map whose kernel is
that of the projection `V → V_N`, so that `f` embeds the Jacquet module `V_N` into `W`. If `W` is
torsion-free over the domain `k` and `A` acts on the image of `f` through a character `ψ`, then `ψ`
is the only Jacquet exponent. -/
theorem isJacquetExponent_iff_eq_of_ker_eq [IsDomain k] [Module.IsTorsionFree k W]
    {f : V →ₗ[k] W} (hf : f ≠ 0) (hker : LinearMap.ker f = Coinvariants.ker (ρ.comp N.subtype))
    {ψ : A →* kˣ} (h : ∀ a v, f (ρ (φ a) v) = (ψ a : k) • f v) :
    IsJacquetExponent ρ N φ χ ↔ χ = ψ := by
  simp only [isJacquetExponent_iff_exists_notMem_ker, ← hker, LinearMap.mem_ker, map_sub, map_smul,
    h, ← sub_smul]
  constructor
  · rintro ⟨v, hv, hχ⟩
    refine MonoidHom.ext fun a ↦ Units.ext (sub_eq_zero.1 ?_).symm
    exact (smul_eq_zero.1 (hχ a)).resolve_right hv
  · rintro rfl
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hf
    exact ⟨v, hv, fun a ↦ by simp⟩

section BaseChange

variable {L : Type*} [CommRing L] [Algebra k L]

/-- The Jacquet exponents of `L ⊗ ρ` are the characters with a nonzero eigenspace in the scalar
extension `L ⊗ V_N` of the Jacquet module of `ρ`. -/
theorem isJacquetExponent_baseChange_iff_charEigenspace_ne_bot {χ : A →* Lˣ} :
    IsJacquetExponent (ρ.baseChange L) N φ χ ↔
      charEigenspace (baseChange L ((ρ.toCoinvariants N).comp φ)) χ ≠ ⊥ := by
  -- Restrict the comparison `L ⊗ V_N ≃ (L ⊗ V)_N` of representations of `P ⧸ N` to `A`.
  let ψ := (QuotientGroup.mk' N).comp φ
  have hρ : (ρ.quotientToCoinvariants N).comp ψ = (ρ.toCoinvariants N).comp φ := by
    rw [← MonoidHom.comp_assoc, ofQuotient_comp_mk']
  have hL : ((ρ.baseChange L).quotientToCoinvariants N).comp ψ =
      ((ρ.baseChange L).toCoinvariants N).comp φ := by
    rw [← MonoidHom.comp_assoc, ofQuotient_comp_mk']
  have e := ((quotientToCoinvariantsBaseChangeEquiv L ρ N).res ψ).charEigenspaceEquiv χ
  rw [isJacquetExponent_def, ← hL, ← Submodule.nontrivial_iff_ne_bot, ← e.nontrivial_congr,
    ← baseChange_comp, hρ, Submodule.nontrivial_iff_ne_bot]

/-- **Free extension of scalars preserves and reflects Jacquet exponents**: a character `χ` with
values in the base ring is a Jacquet exponent of `ρ` exactly when it is one of `L ⊗ ρ`. -/
@[simp]
theorem isJacquetExponent_baseChange_comp_iff [Module.Free k L] [Nontrivial L] :
    IsJacquetExponent (ρ.baseChange L) N φ ((Units.map (algebraMap k L : k →* L)).comp χ) ↔
      IsJacquetExponent ρ N φ χ :=
  isJacquetExponent_baseChange_iff_charEigenspace_ne_bot.trans
    (charEigenspace_baseChange_comp_eq_bot_iff _ χ).not

end BaseChange

end Ring

section Field

variable {k P A V : Type*} [Field k] [Group P] [AddCommGroup V] [Module k V]
  {ρ : Representation k P V} {N : Subgroup P} [N.Normal]

section Monoid

variable [Monoid A] {φ : A →* P} {χ : A →* kˣ}

/-- If `φ a` acts on `V` by a scalar `c`, then every Jacquet exponent takes the value `c`
at `a`. -/
theorem IsJacquetExponent.apply_eq (h : IsJacquetExponent ρ N φ χ) {a : A} {c : k}
    (hc : ∀ v, ρ (φ a) v = c • v) : (χ a : k) = c := by
  obtain ⟨v, hv, h⟩ := isJacquetExponent_iff_exists_notMem_ker.1 h
  have ha := h a
  rw [hc, ← sub_smul] at ha
  by_contra hne
  exact hv ((Submodule.smul_mem_iff _ (sub_ne_zero.2 (Ne.symm hne))).1 ha)

/-- Jacquet exponents take equal values at elements with equal images in `P`. -/
theorem IsJacquetExponent.apply_eq_apply (h : IsJacquetExponent ρ N φ χ) {a a' : A}
    (ha : φ a = φ a') : χ a = χ a' := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [mem_charEigenspace_iff] at hx
  refine Units.ext (smul_left_injective k hx0 ?_)
  simp only [← hx, MonoidHom.comp_apply, ha]

/-- **Jacquet exponents after an extension of scalars.** Let `ρ` be a representation over an
algebraically closed field `k` and let `L` be a domain over `k`. The Jacquet exponents of `L ⊗ ρ`
are the Jacquet exponents of `ρ`, with their values mapped to `L`. -/
theorem isJacquetExponent_baseChange_iff [IsAlgClosed k] {L : Type*} [CommRing L] [IsDomain L]
    [Algebra k L] {χ : A →* Lˣ} : IsJacquetExponent (ρ.baseChange L) N φ χ ↔
      ∃ χ₀ : A →* kˣ, (Units.map (algebraMap k L : k →* L)).comp χ₀ = χ ∧
        IsJacquetExponent ρ N φ χ₀ :=
  isJacquetExponent_baseChange_iff_charEigenspace_ne_bot.trans
    (charEigenspace_baseChange_ne_bot_iff _ χ)

end Monoid

variable [Group A] {φ : A →* P}

/-- **The Jacquet exponents of a smooth representation are smooth characters**, if `φ` is
continuous. -/
theorem IsJacquetExponent.isSmoothCharacter [TopologicalSpace P]
    [SeparatelyContinuousMul P] [TopologicalSpace A] [SeparatelyContinuousMul A] [ρ.IsSmooth]
    {χ : A →* kˣ} (h : IsJacquetExponent ρ N φ χ) (hφ : Continuous φ) : IsSmoothCharacter χ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [mem_charEigenspace_iff] at hx
  refine isSmoothCharacter_iff.2 <| Subgroup.isOpen_mono
    (H₁ := ((ρ.toCoinvariants N).stabilizer x).comap φ) (fun a ha ↦ ?_)
    ((IsSmooth.isOpen_stabilizer x).preimage hφ)
  rw [Subgroup.mem_comap, mem_stabilizer, ← MonoidHom.comp_apply, hx] at ha
  exact Units.ext (smul_left_injective k hx0 (by simpa using ha))

end Field

end Representation
