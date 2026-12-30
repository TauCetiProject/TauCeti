/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.InverseLimit
public import TauCeti.RingTheory.FormalGroup.Module.Point
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic

/-!
# The universal cover of a formal module

Let `ρ` be a formal `A`-module on a formal group law `F` over an `A`-algebra `R`, let `a ∈ A`, and
let `S` be a complete Hausdorff linearly topologised `R`-algebra. The *universal cover* of `ρ` along
`a` has as `S`-points the inverse limit of the `A`-module `F(S)` of topologically nilpotent points
along multiplication by `a`,

`lim (⋯ → F(S) → F(S) → F(S))`,

that is the sequences `(xₙ)` in `F(S)` with `a • xₙ₊₁ = xₙ`, with the inverse-limit topology. The
main case is that of a discrete valuation ring `A` and a uniformizer `a`.

The scalar `a` acts bijectively on the universal cover, which is therefore a module over every
localization `E = A[1/a]`; for a discrete valuation ring and a uniformizer, `E` is the fraction
field. The construction is functorial in `S` and in `ρ`.

As for `TauCeti.FormalModule.idealPointSubmodule`, the module structure on the points `F(S)` is not
a global instance: use `letI := ρ.isComm` and `letI := ρ.topNilpotentPointModule S`.

## Main definitions

* `TauCeti.FormalModule.universalCover ρ a S`: the universal cover, as a submodule of the sequences
  in `F(S)`.
* `TauCeti.FormalModule.universalCoverProj`: its coordinates, as continuous linear maps to `F(S)`.
* `TauCeti.FormalModule.universalCoverLift`: its universal property: a compatible family of
  continuous linear maps to `F(S)` induces a continuous linear map to the universal cover.
* `TauCeti.FormalModule.universalCoverModule`: its module structure over `A[1/a]`.
* `TauCeti.FormalModule.mapUniversalCover`: the map induced by a continuous algebra map `S → T`.
* `TauCeti.FormalModule.Hom.toUniversalCoverContinuousLinearMap`: the map induced by a homomorphism
  of formal modules.
* `TauCeti.FormalModule.universalCoverContinuousLinearEquiv`: the equivalence induced by an
  isomorphism of formal modules.

## Main results

* `TauCeti.FormalModule.bijective_smul_universalCover`: `a` acts bijectively on the universal cover.
* `TauCeti.FormalModule.coe_invSelf_pow_smul_universalCover`: `a⁻ᵏ` acts on the universal cover by
  shifting the coordinates by `k`.
* `TauCeti.FormalModule.continuousConstSMul_universalCoverModule`: every element of `A[1/a]` acts
  continuously on the universal cover.
* `TauCeti.FormalModule.universalCoverProj_zero_surjective`: if `a` acts surjectively on `F(S)`,
  the zeroth coordinate, from the universal cover to `F(S)`, is surjective.
* `TauCeti.FormalModule.universalCoverProj_zero_bijective`: if `a` acts bijectively on `F(S)`, this
  coordinate is bijective.

## References

* P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Camb. J. Math. 1 (2013), §3.1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.2.1.
-/

public section

noncomputable section

namespace TauCeti.FormalModule

open FormalGroup

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {F G : FormalGroup R}
variable (ρ : FormalModule A F) (a : A)
variable (S : Type*) [CommRing S] [Algebra R S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]

/-- The `S`-points of the universal cover of a formal module `ρ` along the scalar `a`: the
sequences `(xₙ)` of topologically nilpotent points with `a • xₙ₊₁ = xₙ`. -/
def universalCover :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    Submodule A (ℕ → F.TopNilpotentPoint S) :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  (algebraMap A (Module.End A (F.TopNilpotentPoint S)) a).inverseLimit

-- This holds by definition, so the lemmas on `Module.End.inverseLimit` apply below to elements of
-- `ρ.universalCover a S`.
/-- The universal cover is the inverse limit of the points along multiplication by `a`. -/
theorem universalCover_eq_inverseLimit :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    ρ.universalCover a S =
      (algebraMap A (Module.End A (F.TopNilpotentPoint S)) a).inverseLimit :=
  (rfl)

variable {a S}

@[simp]
theorem mem_universalCover {x : ℕ → F.TopNilpotentPoint S} :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    x ∈ ρ.universalCover a S ↔ ∀ n, a • x (n + 1) = x n := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  simp only [universalCover_eq_inverseLimit, Module.End.mem_inverseLimit,
    Module.algebraMap_end_apply]

variable {ρ}

-- The next two lemmas have high priority so that `simp` tries them before `smul_topNilpotentPoint`,
-- which rewrites every scalar multiple of a point.
/-- Multiplication by `a` carries each coordinate of a point of the universal cover to the
preceding one. -/
@[simp high]
theorem smul_universalCover_coe_succ (x : ρ.universalCover a S) (n : ℕ) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    a • (x : ℕ → F.TopNilpotentPoint S) (n + 1) = (x : ℕ → F.TopNilpotentPoint S) n :=
  ρ.mem_universalCover.1 x.property n

/-- Multiplication by `a ^ k` carries the coordinate of index `n + k` to that of index `n`. -/
@[simp high]
theorem pow_smul_universalCover_coe_add (x : ρ.universalCover a S) (n k : ℕ) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    a ^ k • (x : ℕ → F.TopNilpotentPoint S) (n + k) = (x : ℕ → F.TopNilpotentPoint S) n := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  simpa only [← map_pow, Module.algebraMap_end_apply] using
    Module.End.pow_apply_inverseLimit_coe_add
      (φ := algebraMap A (Module.End A (F.TopNilpotentPoint S)) a) x n k

/-- Two points of the universal cover are equal if their coordinates of large index are. -/
theorem universalCover_ext {x y : ρ.universalCover a S} (N : ℕ)
    (h : ∀ n, N ≤ n → ((x : ℕ → F.TopNilpotentPoint S) n).val =
      ((y : ℕ → F.TopNilpotentPoint S) n).val) : x = y :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  Module.End.inverseLimit_ext (φ := algebraMap A (Module.End A (F.TopNilpotentPoint S)) a) N
    fun n hn ↦ TopNilpotentPoint.ext (h n hn)

/-- The coordinates in `S` embed the universal cover in the space of sequences in `S`. -/
theorem isEmbedding_val_universalCover :
    Topology.IsEmbedding fun (x : ρ.universalCover a S) (n : ℕ) ↦
      ((x : ℕ → F.TopNilpotentPoint S) n).val :=
  (Topology.IsEmbedding.piMap fun _ ↦ TopNilpotentPoint.isEmbedding_val).comp .subtypeVal

/-- A map to the universal cover is continuous exactly when its coordinates in `S` are. -/
theorem continuous_universalCover_iff {X : Type*} [TopologicalSpace X]
    {f : X → ρ.universalCover a S} :
    Continuous f ↔ ∀ n, Continuous fun x ↦ ((f x : ℕ → F.TopNilpotentPoint S) n).val :=
  isEmbedding_val_universalCover.continuous_iff.trans continuous_pi_iff

variable (ρ a S) in
/-- The `n`-th coordinate, as a continuous linear map from the universal cover to the points of the
formal module. -/
def universalCoverProj (n : ℕ) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    ρ.universalCover a S →L[A] F.TopNilpotentPoint S :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  (ContinuousLinearMap.proj n).comp (ρ.universalCover a S).subtypeL

@[simp]
theorem universalCoverProj_apply (n : ℕ) (x : ρ.universalCover a S) :
    ρ.universalCoverProj a S n x = (x : ℕ → F.TopNilpotentPoint S) n :=
  (rfl)

variable (ρ a) in
/-- The universal property of the universal cover: continuous linear maps `fₙ` to the points of the
formal module with `a • fₙ₊₁ = fₙ` are the coordinates of a continuous linear map to the universal
cover, which is unique by `TauCeti.FormalModule.universalCover_ext`. -/
def universalCoverLift {N : Type*} [AddCommMonoid N] [Module A N] [TopologicalSpace N]
    (f : letI := ρ.isComm
      letI := ρ.topNilpotentPointModule S
      ℕ → N →L[A] F.TopNilpotentPoint S)
    (hf : letI := ρ.isComm
      letI := ρ.topNilpotentPointModule S
      ∀ n x, a • f (n + 1) x = f n x) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    N →L[A] ρ.universalCover a S :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  (ContinuousLinearMap.pi f).codRestrict (ρ.universalCover a S) fun x ↦
    ρ.mem_universalCover.2 fun n ↦ hf n x

@[simp]
theorem coe_universalCoverLift {N : Type*} [AddCommMonoid N] [Module A N] [TopologicalSpace N]
    (f : letI := ρ.isComm
      letI := ρ.topNilpotentPointModule S
      ℕ → N →L[A] F.TopNilpotentPoint S)
    (hf : letI := ρ.isComm
      letI := ρ.topNilpotentPointModule S
      ∀ n x, a • f (n + 1) x = f n x) (x : N) (n : ℕ) :
    (ρ.universalCoverLift a f hf x : ℕ → F.TopNilpotentPoint S) n = f n x := by
  simp only [universalCoverLift, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.pi_apply]

/-- If multiplication by `a` is surjective on the points of the formal module, then every point is
the zeroth coordinate of a point of the universal cover. -/
theorem universalCoverProj_zero_surjective
    (h : letI := ρ.isComm
      letI := ρ.topNilpotentPointModule S
      Function.Surjective fun x : F.TopNilpotentPoint S ↦ a • x) :
    Function.Surjective (ρ.universalCoverProj a S 0) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  intro z
  obtain ⟨x, hx⟩ := Module.End.inverseLimit_coe_zero_surjective
    (φ := algebraMap A (Module.End A (F.TopNilpotentPoint S)) a)
    (by simpa only [Function.Surjective, Module.algebraMap_end_apply] using h) z
  exact ⟨x, (universalCoverProj_apply 0 x).trans hx⟩

/-- If `a` acts bijectively on the points over `S`, a point of the universal cover along `a` is
determined by its zeroth coordinate, which is arbitrary. -/
theorem universalCoverProj_zero_bijective
    (hb : Function.Bijective ((ρ.act a).toTopNilpotentPointHom S)) :
    Function.Bijective (ρ.universalCoverProj a S 0) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  have h := Module.End.inverseLimit_coe_zero_bijective
    (φ := algebraMap A (Module.End A (F.TopNilpotentPoint S)) a)
    (by simpa only [Function.Bijective, Function.Injective, Function.Surjective,
      Module.algebraMap_end_apply, ρ.smul_topNilpotentPoint] using hb)
  simp only [Function.Bijective, Function.Injective, Function.Surjective, universalCoverProj_apply]
  rw [universalCover_eq_inverseLimit]
  exact h

/-! ### The action of `A[1/a]` -/

variable (ρ a S)

/-- The scalar `a` acts bijectively on the universal cover along `a`. -/
theorem bijective_smul_universalCover :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    Function.Bijective fun x : ρ.universalCover a S ↦ a • x :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  Module.End.bijective_smul_inverseLimit a

variable (E : Type*) [CommRing E] [Algebra A E] [IsLocalization.Away a E]

/-- The universal cover along `a` is a module over `E = A[1/a]`. Its restriction to `A` is the
original module structure, by `TauCeti.FormalModule.isScalarTower_universalCoverModule`. -/
@[instance_reducible]
def universalCoverModule : Module E (ρ.universalCover a S) :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  (ρ.bijective_smul_universalCover a S).localizationAwayModule E

/-- The action of `E = A[1/a]` on the universal cover extends the original action of `A`. -/
theorem isScalarTower_universalCoverModule :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.universalCoverModule a S E
    IsScalarTower A E (ρ.universalCover a S) :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  (ρ.bijective_smul_universalCover a S).isScalarTower_localizationAwayModule E

section InvSelf

variable {ρ a S}

/-- The element `a⁻ᵏ` of `A[1/a]` shifts the coordinates of a point of the universal cover
by `k`. -/
@[simp]
theorem coe_invSelf_pow_smul_universalCover (x : ρ.universalCover a S) (n k : ℕ) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.universalCoverModule a S E
    (((IsLocalization.Away.invSelf a : E) ^ k • x : ρ.universalCover a S) :
      ℕ → F.TopNilpotentPoint S) n = (x : ℕ → F.TopNilpotentPoint S) (n + k) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.universalCoverModule a S E
  have := ρ.isScalarTower_universalCoverModule a S E
  have h : a ^ k • ((IsLocalization.Away.invSelf a : E) ^ k • x) = x := by
    rw [← algebraMap_smul E, smul_smul, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf,
      one_pow, one_smul]
  conv_rhs => rw [← h]
  rw [Submodule.coe_smul, Pi.smul_apply, pow_smul_universalCover_coe_add]

/-- The element `a⁻¹` of `A[1/a]` shifts the coordinates of a point of the universal cover. -/
@[simp]
theorem coe_invSelf_smul_universalCover (x : ρ.universalCover a S) (n : ℕ) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.universalCoverModule a S E
    (((IsLocalization.Away.invSelf a : E) • x : ρ.universalCover a S) :
      ℕ → F.TopNilpotentPoint S) n = (x : ℕ → F.TopNilpotentPoint S) (n + 1) := by
  simpa only [pow_one] using coe_invSelf_pow_smul_universalCover E x n 1

end InvSelf

/-- Every element of `E = A[1/a]` acts continuously on the universal cover. -/
theorem continuousConstSMul_universalCoverModule :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.universalCoverModule a S E
    ContinuousConstSMul E (ρ.universalCover a S) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.universalCoverModule a S E
  have := ρ.isScalarTower_universalCoverModule a S E
  have := ρ.continuousConstSMul_topNilpotentPoint S
  refine ⟨fun e ↦ ?_⟩
  -- Write `e = a⁻ᵏ b` with `b ∈ A`; here `a⁻ᵏ` acts by shifting the coordinates.
  obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj a e
  have he : e = IsLocalization.Away.invSelf a ^ k * algebraMap A E b := by
    rw [← hb, mul_left_comm, ← mul_pow, mul_comm (IsLocalization.Away.invSelf a),
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  have hshift : Continuous fun x : ρ.universalCover a S ↦
      (IsLocalization.Away.invSelf a : E) ^ k • x :=
    continuous_universalCover_iff.2 fun n ↦ by
      simpa only [coe_invSelf_pow_smul_universalCover, id_eq] using
        continuous_universalCover_iff.1 continuous_id (n + k)
  simpa only [he, mul_smul, algebraMap_smul, Function.comp_def] using
    hshift.comp (continuous_const_smul b)

/-! ### Functoriality in the coefficients -/

section Coordinatewise

variable {ρ S} {τ : FormalModule A G} {T : Type*} [CommRing T] [Algebra R T] [UniformSpace T]
  [IsUniformAddGroup T] [CompleteSpace T] [T2Space T] [IsTopologicalRing T] [IsLinearTopology T T]

/-- The map of universal covers applying a continuous linear map of points to every coordinate. -/
private def coordinatewise
    (g : letI := ρ.isComm
      letI := τ.isComm
      letI := ρ.topNilpotentPointModule S
      letI := τ.topNilpotentPointModule T
      F.TopNilpotentPoint S →L[A] G.TopNilpotentPoint T) :
    letI := ρ.isComm
    letI := τ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := τ.topNilpotentPointModule T
    ρ.universalCover a S →L[A] τ.universalCover a T :=
  letI := ρ.isComm
  letI := τ.isComm
  letI := ρ.topNilpotentPointModule S
  letI := τ.topNilpotentPointModule T
  τ.universalCoverLift a (fun n ↦ g.comp (ρ.universalCoverProj a S n)) fun n x ↦ by
    simp only [ContinuousLinearMap.comp_apply, universalCoverProj_apply, ← map_smul,
      smul_universalCover_coe_succ]

private theorem coe_coordinatewise
    (g : letI := ρ.isComm
      letI := τ.isComm
      letI := ρ.topNilpotentPointModule S
      letI := τ.topNilpotentPointModule T
      F.TopNilpotentPoint S →L[A] G.TopNilpotentPoint T) (x : ρ.universalCover a S) (n : ℕ) :
    (coordinatewise a g x : ℕ → G.TopNilpotentPoint T) n =
      g ((x : ℕ → F.TopNilpotentPoint S) n) := by
  simp only [coordinatewise, coe_universalCoverLift, ContinuousLinearMap.comp_apply,
    universalCoverProj_apply]

end Coordinatewise

section Coefficients

variable {S}
variable {T U : Type*} [CommRing T] [Algebra R T] [UniformSpace T] [IsUniformAddGroup T]
  [CompleteSpace T] [T2Space T] [IsTopologicalRing T] [IsLinearTopology T T]
  [CommRing U] [Algebra R U] [UniformSpace U] [IsUniformAddGroup U]
  [CompleteSpace U] [T2Space U] [IsTopologicalRing U] [IsLinearTopology U U]

/-- A continuous algebra map acts on the universal cover coordinatewise. -/
def mapUniversalCover (φ : S →A[R] T) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.topNilpotentPointModule T
    ρ.universalCover a S →L[A] ρ.universalCover a T :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  letI := ρ.topNilpotentPointModule T
  coordinatewise a (ρ.mapTopNilpotentPoint φ)

@[simp]
theorem coe_mapUniversalCover (φ : S →A[R] T) (x : ρ.universalCover a S) (n : ℕ) :
    (ρ.mapUniversalCover a φ x : ℕ → F.TopNilpotentPoint T) n =
      TopNilpotentPoint.map F φ ((x : ℕ → F.TopNilpotentPoint S) n) :=
  (coe_coordinatewise a _ x n).trans (ρ.mapTopNilpotentPoint_apply φ _)

@[simp]
theorem mapUniversalCover_id :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    ρ.mapUniversalCover a (ContinuousAlgHom.id R S) =
      ContinuousLinearMap.id A (ρ.universalCover a S) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  exact ContinuousLinearMap.ext fun x ↦ universalCover_ext 0 fun n _ ↦ by simp

@[simp]
theorem mapUniversalCover_comp (ψ : T →A[R] U) (φ : S →A[R] T) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := ρ.topNilpotentPointModule T
    letI := ρ.topNilpotentPointModule U
    ρ.mapUniversalCover a (ψ.comp φ) =
      (ρ.mapUniversalCover a ψ).comp (ρ.mapUniversalCover a φ) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.topNilpotentPointModule T
  let _ := ρ.topNilpotentPointModule U
  exact ContinuousLinearMap.ext fun x ↦ universalCover_ext 0 fun n _ ↦ by simp

end Coefficients

/-! ### Functoriality in the formal module -/

namespace Hom

variable {ρ} {τ : FormalModule A G}

/-- A homomorphism of formal modules acts on universal covers coordinatewise. -/
def toUniversalCoverContinuousLinearMap (f : ρ.Hom τ) :
    letI := ρ.isComm
    letI := τ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := τ.topNilpotentPointModule S
    ρ.universalCover a S →L[A] τ.universalCover a S :=
  letI := ρ.isComm
  letI := τ.isComm
  letI := ρ.topNilpotentPointModule S
  letI := τ.topNilpotentPointModule S
  coordinatewise a (f.toTopNilpotentPointContinuousLinearMap S)

variable {S}

@[simp]
theorem coe_toUniversalCoverContinuousLinearMap (f : ρ.Hom τ) (x : ρ.universalCover a S) (n : ℕ) :
    (f.toUniversalCoverContinuousLinearMap a S x : ℕ → G.TopNilpotentPoint S) n =
      f.toFormalGroupHom.toTopNilpotentPointHom S ((x : ℕ → F.TopNilpotentPoint S) n) :=
  (coe_coordinatewise a _ x n).trans (f.toTopNilpotentPointContinuousLinearMap_apply _)

@[simp]
theorem toUniversalCoverContinuousLinearMap_id (ρ : FormalModule A F) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    (id ρ).toUniversalCoverContinuousLinearMap a S =
      ContinuousLinearMap.id A (ρ.universalCover a S) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  exact ContinuousLinearMap.ext fun x ↦ universalCover_ext 0 fun n _ ↦ by simp

@[simp]
theorem toUniversalCoverContinuousLinearMap_comp {H : FormalGroup R} {υ : FormalModule A H}
    (g : τ.Hom υ) (f : ρ.Hom τ) :
    letI := ρ.isComm
    letI := τ.isComm
    letI := υ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := τ.topNilpotentPointModule S
    letI := υ.topNilpotentPointModule S
    (g.comp f).toUniversalCoverContinuousLinearMap a S =
      (g.toUniversalCoverContinuousLinearMap a S).comp
        (f.toUniversalCoverContinuousLinearMap a S) := by
  let _ := ρ.isComm
  let _ := τ.isComm
  let _ := υ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := τ.topNilpotentPointModule S
  let _ := υ.topNilpotentPointModule S
  exact ContinuousLinearMap.ext fun x ↦ universalCover_ext 0 fun n _ ↦ by simp

/-- The maps of universal covers induced by a homomorphism of formal modules and by a change of
coefficients commute. -/
theorem toUniversalCoverContinuousLinearMap_mapUniversalCover {T : Type*} [CommRing T]
    [Algebra R T] [UniformSpace T] [IsUniformAddGroup T] [CompleteSpace T] [T2Space T]
    [IsTopologicalRing T] [IsLinearTopology T T] (f : ρ.Hom τ) (φ : S →A[R] T)
    (x : ρ.universalCover a S) :
    f.toUniversalCoverContinuousLinearMap a T (ρ.mapUniversalCover a φ x) =
      τ.mapUniversalCover a φ (f.toUniversalCoverContinuousLinearMap a S x) :=
  universalCover_ext 0 fun n _ ↦ by
    simp only [coe_toUniversalCoverContinuousLinearMap, coe_mapUniversalCover,
      FormalGroupHom.toTopNilpotentPointHom_map]

end Hom

variable {ρ} in
/-- An isomorphism of formal group laws intertwining two formal-module structures induces a
continuous linear equivalence of universal covers. -/
def universalCoverContinuousLinearEquiv {τ : FormalModule A G} (e : FormalGroupIso F G)
    (he : ∀ b, e.toHom.comp (ρ.act b) = (τ.act b).comp e.toHom) :
    letI := ρ.isComm
    letI := τ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := τ.topNilpotentPointModule S
    ρ.universalCover a S ≃L[A] τ.universalCover a S :=
  letI := ρ.isComm
  letI := τ.isComm
  letI := ρ.topNilpotentPointModule S
  letI := τ.topNilpotentPointModule S
  let f : ρ.Hom τ := ⟨e.toHom, he⟩
  let g : τ.Hom ρ := ⟨e.symm.toHom, ρ.comp_act_symm e he⟩
  .ofContinuousLinearMap (f.toUniversalCoverContinuousLinearMap a S)
    (g.toUniversalCoverContinuousLinearMap a S)
    (ContinuousLinearMap.ext fun x ↦ universalCover_ext 0 fun n _ ↦ by
      simp [f, g, ← AddMonoidHom.comp_apply, ← FormalGroupHom.toTopNilpotentPointHom_comp])
    (ContinuousLinearMap.ext fun x ↦ universalCover_ext 0 fun n _ ↦ by
      simp [f, g, ← AddMonoidHom.comp_apply, ← FormalGroupHom.toTopNilpotentPointHom_comp])

section Equiv

variable {ρ S} {τ : FormalModule A G} (e : FormalGroupIso F G)
  (he : ∀ b, e.toHom.comp (ρ.act b) = (τ.act b).comp e.toHom)

@[simp]
theorem coe_universalCoverContinuousLinearEquiv (x : ρ.universalCover a S) (n : ℕ) :
    (universalCoverContinuousLinearEquiv a S e he x : ℕ → G.TopNilpotentPoint S) n =
      e.toHom.toTopNilpotentPointHom S ((x : ℕ → F.TopNilpotentPoint S) n) := by
  simp only [universalCoverContinuousLinearEquiv, ContinuousLinearEquiv.coe_ofContinuousLinearMap,
    Hom.coe_toUniversalCoverContinuousLinearMap]

/-- The inverse equivalence evaluates the inverse formal-group isomorphism. -/
theorem coe_universalCoverContinuousLinearEquiv_symm (x : τ.universalCover a S) (n : ℕ) :
    ((universalCoverContinuousLinearEquiv a S e he).symm x : ℕ → F.TopNilpotentPoint S) n =
      e.invHom.toTopNilpotentPointHom S ((x : ℕ → G.TopNilpotentPoint S) n) := by
  simp only [universalCoverContinuousLinearEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, Hom.coe_toUniversalCoverContinuousLinearMap,
    FormalGroupIso.symm_toHom]

/-- The equivalence of universal covers induced by an isomorphism of formal modules is natural in
the coefficients. -/
theorem universalCoverContinuousLinearEquiv_mapUniversalCover {T : Type*} [CommRing T]
    [Algebra R T] [UniformSpace T] [IsUniformAddGroup T] [CompleteSpace T] [T2Space T]
    [IsTopologicalRing T] [IsLinearTopology T T] (φ : S →A[R] T) (x : ρ.universalCover a S) :
    universalCoverContinuousLinearEquiv a T e he (ρ.mapUniversalCover a φ x) =
      τ.mapUniversalCover a φ (universalCoverContinuousLinearEquiv a S e he x) :=
  universalCover_ext 0 fun n _ ↦ by
    simp only [coe_universalCoverContinuousLinearEquiv, coe_mapUniversalCover,
      FormalGroupHom.toTopNilpotentPointHom_map]

variable (ρ) in
/-- The identity formal-group isomorphism induces the identity on universal covers. -/
@[simp]
theorem universalCoverContinuousLinearEquiv_refl :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    universalCoverContinuousLinearEquiv a S (FormalGroupIso.refl F) (fun _ ↦ by simp) =
      ContinuousLinearEquiv.refl A (ρ.universalCover a S) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  exact ContinuousLinearEquiv.ext <| funext fun x ↦ universalCover_ext 0 fun n _ ↦ by simp

/-- The inverse intertwining isomorphism induces the inverse equivalence of universal covers. -/
@[simp]
theorem universalCoverContinuousLinearEquiv_symm :
    letI := ρ.isComm
    letI := τ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := τ.topNilpotentPointModule S
    (universalCoverContinuousLinearEquiv a S e he).symm =
      universalCoverContinuousLinearEquiv a S e.symm (ρ.comp_act_symm e he) := by
  let _ := ρ.isComm
  let _ := τ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := τ.topNilpotentPointModule S
  exact ContinuousLinearEquiv.ext <| funext fun x ↦ universalCover_ext 0 fun n _ ↦ by
    simp [coe_universalCoverContinuousLinearEquiv_symm]

-- The simp lemma `universalCoverContinuousLinearEquiv_symm` rewrites the inverse equivalence, so
-- `simp` needs the next two lemmas in place of `ContinuousLinearEquiv.symm_apply_apply` and
-- `ContinuousLinearEquiv.apply_symm_apply`.
/-- The equivalence induced by the inverse intertwining isomorphism is a left inverse. -/
@[simp]
theorem universalCoverContinuousLinearEquiv_symm_apply_apply (x : ρ.universalCover a S) :
    universalCoverContinuousLinearEquiv a S e.symm (ρ.comp_act_symm e he)
      (universalCoverContinuousLinearEquiv a S e he x) = x := by
  let _ := ρ.isComm
  let _ := τ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := τ.topNilpotentPointModule S
  rw [← universalCoverContinuousLinearEquiv_symm a e he, ContinuousLinearEquiv.symm_apply_apply]

/-- The equivalence induced by the inverse intertwining isomorphism is a right inverse. -/
@[simp]
theorem universalCoverContinuousLinearEquiv_apply_symm_apply (x : τ.universalCover a S) :
    universalCoverContinuousLinearEquiv a S e he
      (universalCoverContinuousLinearEquiv a S e.symm (ρ.comp_act_symm e he) x) = x := by
  let _ := ρ.isComm
  let _ := τ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := τ.topNilpotentPointModule S
  rw [← universalCoverContinuousLinearEquiv_symm a e he, ContinuousLinearEquiv.apply_symm_apply]

/-- The equivalence of universal covers preserves composition of intertwining isomorphisms. -/
@[simp]
theorem universalCoverContinuousLinearEquiv_trans {H : FormalGroup R} {υ : FormalModule A H}
    (g : FormalGroupIso G H) (hg : ∀ b, g.toHom.comp (τ.act b) = (υ.act b).comp g.toHom) :
    letI := ρ.isComm
    letI := τ.isComm
    letI := υ.isComm
    letI := ρ.topNilpotentPointModule S
    letI := τ.topNilpotentPointModule S
    letI := υ.topNilpotentPointModule S
    (universalCoverContinuousLinearEquiv a S e he).trans
        (universalCoverContinuousLinearEquiv a S g hg) =
      universalCoverContinuousLinearEquiv a S (e.trans g) (ρ.comp_act_trans e g he hg) := by
  let _ := ρ.isComm
  let _ := τ.isComm
  let _ := υ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := τ.topNilpotentPointModule S
  let _ := υ.topNilpotentPointModule S
  exact ContinuousLinearEquiv.ext <| funext fun x ↦ universalCover_ext 0 fun n _ ↦ by simp

end Equiv

end TauCeti.FormalModule
