/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.Basic
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# The rational Tate module of a formal module

Let `ρ` be a formal `A`-module on a formal group law `F` over an `A`-algebra `R`, let `a ∈ A`, and
let `S` be a complete Hausdorff linearly topologised `R`-algebra. The points of the universal cover
of `ρ` along `a` are the sequences `(xₙ)` in `F(S)` with `a • xₙ₊₁ = xₙ`. This file studies the
points whose zeroth coordinate is killed by a power of `a`; then the same holds for all coordinates.
They form a submodule over `E = A[1/a]`, the *rational Tate module* of `ρ`. The points with `x₀ = 0`
are the compatible sequences of `aⁿ`-torsion points, that is, the elements of the Tate module, and
every element of the rational Tate module is carried to one of them by a power of `a`.

## Main definitions

* `TauCeti.FormalModule.rationalTateModule`: the rational Tate module, as an `A[1/a]`-submodule of
  the universal cover.

## Main results

* `TauCeti.FormalModule.mem_rationalTateModule_iff_exists_pow_smul`: a point lies in the rational
  Tate module exactly when some `aᵏ` carries it to a point with zeroth coordinate `0`.
* `TauCeti.FormalModule.exists_mem_rationalTateModule_coe_zero_eq`: if `a` acts surjectively on the
  `a`-power torsion, every torsion point is the zeroth coordinate of an element of the rational Tate
  module.
* `TauCeti.FormalModule.rationalTateModule_eq_span`: generators of the Tate module over `A` generate
  the rational Tate module over `A[1/a]`.
* `TauCeti.FormalModule.mapUniversalCover_mem_rationalTateModule`: functoriality in `S`.
* `TauCeti.FormalModule.universalCoverContinuousLinearEquiv_mem_rationalTateModule_iff`: isomorphic
  formal modules have the same rational Tate module.

## References

* P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Camb. J. Math. 1 (2013), §3.1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.2.1.
-/

public section

noncomputable section

namespace TauCeti.FormalModule

open FormalGroup

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {F : FormalGroup R}
variable (ρ : FormalModule A F) (a : A)
variable (S : Type*) [CommRing S] [Algebra R S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
variable (E : Type*) [CommRing E] [Algebra A E] [IsLocalization.Away a E]

/-- The **rational Tate module** of a formal module `ρ` along `a`: the points of the universal cover
whose zeroth coordinate is killed by a power of `a`. It is the localization of the Tate module, the
submodule of points with zeroth coordinate `0`, as a submodule over `E = A[1/a]`. -/
def rationalTateModule :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.universalCoverModule a S E
    Submodule E (ρ.universalCover a S) :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  letI := ρ.universalCoverModule a S E
  have := ρ.isScalarTower_universalCoverModule a S E
  have := isLocalizedModule_id (Submonoid.powers a) (ρ.universalCover a S) E
  (LinearMap.ker (ρ.universalCoverProj a S 0).toLinearMap).localized' E (Submonoid.powers a) .id

variable {ρ a S E}

/-- A point of the universal cover lies in the rational Tate module exactly when some power of `a`
carries it to a point of the Tate module, that is, to a point with zeroth coordinate `0`. -/
theorem mem_rationalTateModule_iff_exists_pow_smul {x : ρ.universalCover a S} :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.universalCoverModule a S E
    x ∈ ρ.rationalTateModule a S E ↔
      ∃ k : ℕ, ((a ^ k • x : ρ.universalCover a S) : ℕ → F.TopNilpotentPoint S) 0 = 0 := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.universalCoverModule a S E
  have := ρ.isScalarTower_universalCoverModule a S E
  have := isLocalizedModule_id (Submonoid.powers a) (ρ.universalCover a S) E
  refine (Submodule.map_mem_localized'_iff E _ (Submonoid.powers a) .id x).trans ?_
  simp [Submonoid.mem_powers_iff]

/-- A point of the universal cover lies in the rational Tate module exactly when its zeroth
coordinate is killed by a power of `a`. -/
@[simp]
theorem mem_rationalTateModule {x : ρ.universalCover a S} :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.universalCoverModule a S E
    x ∈ ρ.rationalTateModule a S E ↔
      ∃ k : ℕ, a ^ k • (x : ℕ → F.TopNilpotentPoint S) 0 = 0 := by
  simp only [mem_rationalTateModule_iff_exists_pow_smul, Submodule.coe_smul, Pi.smul_apply]

/-- A point of the universal cover lies in the rational Tate module exactly when its coordinate of
any given index `n` is killed by a power of `a`. -/
theorem mem_rationalTateModule_iff_coe (n : ℕ) {x : ρ.universalCover a S} :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.universalCoverModule a S E
    x ∈ ρ.rationalTateModule a S E ↔
      ∃ k : ℕ, a ^ k • (x : ℕ → F.TopNilpotentPoint S) n = 0 := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  have h := pow_smul_universalCover_coe_add x 0 n
  rw [Nat.zero_add] at h
  rw [mem_rationalTateModule]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k + n, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · rw [pow_add, mul_smul, h, hk]
  · rw [← h, smul_comm, hk, smul_zero]

/-- A set generating the Tate module, the points with zeroth coordinate `0`, over `A` generates the
rational Tate module over `A[1/a]`. -/
theorem rationalTateModule_eq_span {s : Set (ρ.universalCover a S)}
    (hs : letI := ρ.isComm
      letI := ρ.topNilpotentPointModule S
      LinearMap.ker (ρ.universalCoverProj a S 0).toLinearMap = Submodule.span A s) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.universalCoverModule a S E
    ρ.rationalTateModule a S E = Submodule.span E s := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.universalCoverModule a S E
  have := ρ.isScalarTower_universalCoverModule a S E
  have := isLocalizedModule_id (Submonoid.powers a) (ρ.universalCover a S) E
  rw [rationalTateModule, hs, Submodule.localized'_span, LinearMap.id_coe, Set.image_id]

/-- If multiplication by `a` is surjective on the points killed by a power of `a`, then each such
point is the zeroth coordinate of an element of the rational Tate module. -/
theorem exists_mem_rationalTateModule_coe_zero_eq
    (h : letI := ρ.isComm
      letI := ρ.topNilpotentPointModule S
      ∀ (k : ℕ) (y : F.TopNilpotentPoint S), a ^ k • y = 0 → ∃ x, a • x = y)
    {k : ℕ} {y : F.TopNilpotentPoint S}
    (hy : letI := ρ.isComm
      letI := ρ.topNilpotentPointModule S
      a ^ k • y = 0) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.universalCoverModule a S E
    ∃ x ∈ ρ.rationalTateModule a S E, (x : ℕ → F.TopNilpotentPoint S) 0 = y := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  -- Divide by `a` repeatedly inside the submodule of points killed by a power of `a`.
  have h' : Function.Surjective fun z : Submodule.torsion' A (F.TopNilpotentPoint S)
      (Submonoid.powers a) ↦ a • z := by
    rintro ⟨z, hz⟩
    obtain ⟨l, hl⟩ := Submodule.mem_torsion'_powers_iff.1 hz
    obtain ⟨x, hx⟩ := h l z hl
    exact ⟨⟨x, Submodule.mem_torsion'_powers_iff.2 ⟨l + 1, by rw [pow_succ, mul_smul, hx, hl]⟩⟩,
      Subtype.ext hx⟩
  obtain ⟨x, hx₀, hx⟩ := exists_forall_smul_succ_eq h'
    ⟨y, Submodule.mem_torsion'_powers_iff.2 ⟨k, hy⟩⟩
  obtain ⟨z, hz⟩ : ∃ z : ρ.universalCover a S, (z : ℕ → F.TopNilpotentPoint S) 0 = y :=
    ⟨⟨fun n ↦ x n, ρ.mem_universalCover.2 fun n ↦ congrArg Subtype.val (hx n)⟩,
      congrArg Subtype.val hx₀⟩
  exact ⟨z, mem_rationalTateModule.2 ⟨k, by rw [hz, hy]⟩, hz⟩

section Map

variable {T : Type*} [CommRing T] [Algebra R T] [UniformSpace T] [IsUniformAddGroup T]
  [CompleteSpace T] [T2Space T] [IsTopologicalRing T] [IsLinearTopology T T]

variable (ρ) in
/-- Continuous algebra maps carry the rational Tate module to the rational Tate module. -/
theorem mapUniversalCover_mem_rationalTateModule (φ : S →A[R] T) {x : ρ.universalCover a S}
    (hx : letI := ρ.isComm
      letI := ρ.topNilpotentPointModule S
      letI := ρ.universalCoverModule a S E
      x ∈ ρ.rationalTateModule a S E) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule T
    letI := ρ.universalCoverModule a T E
    ρ.mapUniversalCover a φ x ∈ ρ.rationalTateModule a T E := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.topNilpotentPointModule T
  obtain ⟨k, hk⟩ := mem_rationalTateModule.1 hx
  refine mem_rationalTateModule.2 ⟨k, ?_⟩
  rw [coe_mapUniversalCover, ← ρ.mapTopNilpotentPoint_apply, ← map_smul, hk, map_zero]

end Map

/-- The equivalence of universal covers induced by an isomorphism of formal modules identifies the
rational Tate modules. -/
@[simp]
theorem universalCoverContinuousLinearEquiv_mem_rationalTateModule_iff {G : FormalGroup R}
    {τ : FormalModule A G} (e : FormalGroupIso F G)
    (he : ∀ b, e.toHom.comp (ρ.act b) = (τ.act b).comp e.toHom) {x : ρ.universalCover a S} :
    letI := ρ.isComm
    letI := τ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := τ.topNilpotentPointModule S
    letI := ρ.universalCoverModule a S E
    letI := τ.universalCoverModule a S E
    universalCoverContinuousLinearEquiv a S e he x ∈ τ.rationalTateModule a S E ↔
      x ∈ ρ.rationalTateModule a S E := by
  let _ := ρ.isComm
  let _ := τ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := τ.topNilpotentPointModule S
  have hinj : Function.Injective (e.toHom.toTopNilpotentPointHom S) :=
    Function.LeftInverse.injective (g := e.invHom.toTopNilpotentPointHom S) fun y ↦ by
      simp [← AddMonoidHom.comp_apply, ← FormalGroupHom.toTopNilpotentPointHom_comp]
  simp only [mem_rationalTateModule_iff_exists_pow_smul, ← map_smul,
    coe_universalCoverContinuousLinearEquiv, map_eq_zero_iff _ hinj]

end TauCeti.FormalModule
