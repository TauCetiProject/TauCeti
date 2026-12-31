/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Saturating
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Topology.Algebra.Algebra.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Integral matrices over the finite adeles

For a Dedekind domain `R` with fraction field `K` (for instance the ring of integers of a number
field), write `𝔸_f` for the finite adeles and `Ô = ∏_v 𝒪_v` for the integral ones. For a finite
index type `ι` of size `n`, this file studies the inclusion `GL_n(Ô) → GL_n(𝔸_f)` induced by
`Ô ⊆ 𝔸_f` (`IsDedekindDomain.FiniteAdeleRing.integralGL`).

It is injective, and its image consists of the matrices whose entries and inverse entries are
integral; it is an open embedding, as `Ô` is open in `𝔸_f`. A matrix of `GL_n(Ô)` carries the
integral vectors `Ô^n` onto themselves, and a matrix of `GL_n(K)` of determinant `1` with integral
entries comes from `SL_n(R)`. Membership in the image of a subgroup of `GL_n(Ô)` cut out by a
condition on the entries is again a condition on the entries, which is how the congruence levels
of `GL₂(𝔸_f)` (`TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel`) are described.
These are the cases `Ô ⊆ 𝔸_f` of the general statements for a subalgebra
(`Matrix.GeneralLinearGroup.mem_range_map_val_iff`,
`IsIdempotentElem.cutGL_mem_range_map_val`, `Matrix.GeneralLinearGroup.forall_mulVec_mem_iff`,
`Matrix.GeneralLinearGroup.forall_inv_mulVec_mem_iff_of_eq_mul`,
`Matrix.GeneralLinearGroup.mem_map_map_val_iff`) and for an open embedding
(`Topology.IsOpenEmbedding.generalLinearGroup_map`).

## Main declarations

* `IsDedekindDomain.FiniteAdeleRing.integralGL`: the inclusion `GL_n(Ô) → GL_n(𝔸_f)`, which is
  `Matrix.GeneralLinearGroup.map` along `Ô ⊆ 𝔸_f`
  (`IsDedekindDomain.FiniteAdeleRing.integralGL_def`).
* `IsDedekindDomain.FiniteAdeleRing.mem_range_integralGL_iff`: its range is the set of matrices
  whose entries and inverse entries are integral.
* `IsIdempotentElem.cutGL_mem_range_integralGL`: cutting along an idempotent finite adele
  preserves `GL_n(Ô)`, and by `IsIdempotentElem.det_cutGL_mem_integralUnits` the determinant of
  the cut is an everywhere-integral unit.
* `IsDedekindDomain.FiniteAdeleRing.isOpenEmbedding_integralGL`: it is an open embedding.
* `IsDedekindDomain.FiniteAdeleRing.forall_mulVec_mem_integralAdeles_iff`: a matrix of `GL_n(Ô)`
  carries a vector to an integral vector exactly when the vector is integral.
* `IsDedekindDomain.FiniteAdeleRing.forall_inv_mulVec_mem_integralAdeles_iff_of_eq_mul`: if
  `g = B k` with `k ∈ GL_n(Ô)`, a vector has integral coordinates in `g` exactly when its
  coordinates in `B` are integral.
* `IsDedekindDomain.FiniteAdeleRing.forall_mul_mem_integralAdeles_iff`: multiplying a rectangular
  matrix on the right by a matrix of `GL_n(Ô)` keeps it integral, and only then.
* `IsDedekindDomain.FiniteAdeleRing.comap_piIntegralAdeles_eq_of_mem_range_integralGL`: a matrix
  of `GL_n(Ô)` carries the integral vectors `Ôⁱ` onto themselves.
* `IsDedekindDomain.FiniteAdeleRing.mem_range_mapGL_of_det_eq_one`: a matrix in `GL_n(K)` of
  determinant `1` whose entries are integral at every finite place comes from `SL_n(R)`.
* `IsDedekindDomain.FiniteAdeleRing.map_algebraMap_mem_range_integralGL_iff`: the intersection of
  `GL_n(K)` with `GL_n(Ô)` is `GL_n(R)`.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_range_integralGL`,
  `IsDedekindDomain.FiniteAdeleRing.isCompact_range_integralGL`: `GL_n(Ô)` is open in `GL_n(𝔸_f)`,
  and compact when the local integer rings are.
* `IsDedekindDomain.FiniteAdeleRing.mem_map_integralGL_iff`: entrywise membership in the image of
  a subgroup of `GL_n(Ô)`.
* `IsDedekindDomain.FiniteAdeleRing.map_subtype_map_integralProj`: integral projection followed
  by inclusion is projection of the adelic matrix.
* `IsDedekindDomain.FiniteAdeleRing.mem_range_integralGL_iff_forall_place`: membership in the
  image of `integralGL` is equivalent to integrality of every local component.
* `IsDedekindDomain.FiniteAdeleRing.map_integralGL_eq_iInf`: a subgroup of `GL_n(Ô)` cut out by
  conditions at the finite places is a product of local subgroups.
* `IsDedekindDomain.FiniteAdeleRing.integralGLResiduePi`: reduction of integral matrices at
  a family of finite places.
* `IsDedekindDomain.FiniteAdeleRing.map_residue_comp_integralProj_eq_one_iff`: an integral matrix
  `u` reduces to `1` at `v` exactly when the entries of `u - 1` have valuation `< 1` at `v`.
* `IsDedekindDomain.FiniteAdeleRing.eventually_map_proj_mem_range`: the component at `v` of a
  matrix of `GL_n(𝔸_f)` lies in `GL_n(𝒪_v)` for all but finitely many finite places `v`.
* `IsDedekindDomain.FiniteAdeleRing.eventually_forall_mem_map_proj_mem_range`: for all but finitely
  many `v` this holds for all matrices in a compact set at once.
* `IsDedekindDomain.FiniteAdeleRing.ofLocalIntegralGL`,
  `IsDedekindDomain.FiniteAdeleRing.map_proj_ofLocalIntegralGL`,
  `IsDedekindDomain.FiniteAdeleRing.ofLocalIntegralGL_mem_range_integralGL`: assemble a family of
  local integral matrices in `∏_v GL_n(𝒪_v)` into a global matrix in the range of `integralGL`.
* `IsDedekindDomain.FiniteAdeleRing.det_integralGL`,
  `IsDedekindDomain.FiniteAdeleRing.map_det_map_integralGL`: compatibility with determinants.
* `IsDedekindDomain.FiniteAdeleRing.map_det_range_integralGL`: `det GL_n(Ô) = Ô^×` for `n ≥ 1`.
* `Matrix.GeneralLinearGroup.IsSaturating.valued_det_apply_eq_one_of_forall_mem`: the determinant
  of a saturating matrix of `g` is a local unit at every place where `g` is integral.
* `IsDedekindDomain.HeightOneSpectrum.mem_range_map_adicCompletionIntegers_iff_valued_det_eq_one`:
  a matrix of size one over `K_v` lies in the image of `GL_1(𝒪_v)` exactly when its determinant has
  valuation `1`.

## Attribution

`IsDedekindDomain.FiniteAdeleRing.eventually_forall_mem_map_proj_mem_range` is adapted from
`New.eventually_mem_spanOn_atPlace_mem_localIntGL` in
`src/Lib/Adelic/TraceFormula/CuspidalComparison.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).

`Matrix.GeneralLinearGroup.IsSaturating.valued_det_apply_eq_one_of_forall_mem` adapts
`New.IsSaturating.v_det_saturatingElem` and its application in
`New.Parameters.norm_finMultiplier_eq_one` from
`src/Lib/Weil/Construction/FiniteMultiplier.lean` and
`src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
[grh-lean at `72fead1`](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC).

`IsDedekindDomain.HeightOneSpectrum.mem_range_map_adicCompletionIntegers_iff_valued_det_eq_one` is
adapted from `New.mem_localIntGL_unit_iff` in `src/Lib/SiegelWeil/RallisInner/SharpData.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean.
-/

public section
noncomputable section

open Topology Matrix
open scoped Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The inclusion `GL_n(Ô) → GL_n(𝔸_f)` induced by `Ô ⊆ 𝔸_f`, for a finite index type `ι` of
size `n`. -/
def integralGL : GL ι (integralAdeles R K) →* GL ι 𝔸ᶠ[R, K] :=
  Matrix.GeneralLinearGroup.map (integralAdeles R K).val.toRingHom

/-- The inclusion `GL_n(Ô) → GL_n(𝔸_f)` is `Matrix.GeneralLinearGroup.map` along `Ô ⊆ 𝔸_f`, so the
general lemmas about `Matrix.GeneralLinearGroup.map` apply to it. -/
theorem integralGL_def :
    integralGL K ι = Matrix.GeneralLinearGroup.map (integralAdeles R K).val.toRingHom :=
  (rfl)

variable {K ι}

/-- The entries of the image of an integral matrix. -/
@[simp]
theorem integralGL_apply (g : GL ι (integralAdeles R K)) (i j : ι) :
    (integralGL K ι g : Matrix ι ι 𝔸ᶠ[R, K]) i j =
      (g : Matrix ι ι (integralAdeles R K)) i j :=
  (rfl)

/-- The image of an integral matrix is the matrix with the same entries, read in `𝔸_f`. Not a
`simp` lemma: `integralGL_apply` already computes the entries. -/
theorem coe_integralGL (g : GL ι (integralAdeles R K)) :
    (integralGL K ι g : Matrix ι ι 𝔸ᶠ[R, K]) =
      (g : Matrix ι ι (integralAdeles R K)).map (integralAdeles R K).val.toRingHom := by
  ext i j
  simp

/-- The entries of the inverse of the image of an integral matrix. -/
@[simp]
theorem integralGL_inv_apply (g : GL ι (integralAdeles R K)) (i j : ι) :
    (↑(integralGL K ι g)⁻¹ : Matrix ι ι 𝔸ᶠ[R, K]) i j =
      (↑g⁻¹ : Matrix ι ι (integralAdeles R K)) i j :=
  (rfl)

/-- The determinant of the image in `GL_n(𝔸_f)` of a matrix of `GL_n(Ô)` is the image in `𝔸_f^×`
of its determinant. -/
@[simp]
theorem det_integralGL (g : GL ι (integralAdeles R K)) :
    Matrix.GeneralLinearGroup.det (integralGL K ι g) =
      Units.map ((integralAdeles R K).val.toRingHom : integralAdeles R K →* 𝔸ᶠ[R, K])
        (Matrix.GeneralLinearGroup.det g) :=
  Matrix.GeneralLinearGroup.map_det _ g

/-- The determinant of the image in `GL_n(𝔸_f)` of a subgroup `H ≤ GL_n(Ô)` is the image in
`𝔸_f^×` of the determinant of `H`. -/
theorem map_det_map_integralGL (H : Subgroup (GL ι (integralAdeles R K))) :
    (H.map (integralGL K ι)).map Matrix.GeneralLinearGroup.det =
      (H.map Matrix.GeneralLinearGroup.det).map
        (Units.map ((integralAdeles R K).val.toRingHom : integralAdeles R K →* 𝔸ᶠ[R, K])) := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  exact MonoidHom.ext fun g ↦ det_integralGL g

variable (K ι) in
/-- **`det GL_n(Ô) = Ô^×`** for `n ≥ 1`: the determinants of the integral matrices are the
everywhere-integral units. -/
theorem map_det_range_integralGL [Nonempty ι] :
    (integralGL K ι (R := R)).range.map Matrix.GeneralLinearGroup.det = integralUnits R K := by
  rw [MonoidHom.range_eq_map, map_det_map_integralGL,
    Subgroup.map_top_of_surjective _ Matrix.GeneralLinearGroup.det_surjective,
    ← MonoidHom.range_eq_map, range_units_map_val_eq_integralUnits]

variable (K ι) in
/-- The inclusion `GL_n(Ô) → GL_n(𝔸_f)` is injective. -/
theorem integralGL_injective : Function.Injective (integralGL K ι (R := R)) :=
  Matrix.GeneralLinearGroup.map_injective Subtype.val_injective

/-- A matrix in `GL_n(𝔸_f)` lies in `GL_n(Ô)` exactly when its entries and the entries of its
inverse are integral. -/
theorem mem_range_integralGL_iff {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ (integralGL K ι).range ↔
      (∀ i j, (g : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K) ∧
        ∀ i j, (↑g⁻¹ : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K :=
  Matrix.GeneralLinearGroup.mem_range_map_val_iff (integralAdeles R K) g

/-- Cutting a matrix of `GL_n(Ô)` along an idempotent finite adele `e` stays in `GL_n(Ô)`, as `e`
is integral. -/
theorem _root_.IsIdempotentElem.cutGL_mem_range_integralGL {e : 𝔸ᶠ[R, K]}
    (he : IsIdempotentElem e) {g : GL ι 𝔸ᶠ[R, K]} (hg : g ∈ (integralGL K ι).range) :
    he.cutGL g ∈ (integralGL K ι).range :=
  he.cutGL_mem_range_map_val (mem_integralAdeles_of_isIdempotentElem he) hg

/-- The determinant of the cut of a matrix of `GL_n(Ô)` along an idempotent finite adele is an
everywhere-integral unit. -/
theorem _root_.IsIdempotentElem.det_cutGL_mem_integralUnits {e : 𝔸ᶠ[R, K]}
    (he : IsIdempotentElem e) {g : GL ι 𝔸ᶠ[R, K]} (hg : g ∈ (integralGL K ι).range) :
    GeneralLinearGroup.det (he.cutGL g) ∈ integralUnits R K := by
  obtain ⟨u, hu⟩ := he.cutGL_mem_range_integralGL hg
  rw [← hu, integralGL_def]
  exact det_map_mem_integralUnits u

/-- **Integral matrices preserve integral vectors.** For `g ∈ GL_n(Ô)`, the vector `g v` is
integral exactly when `v` is: the entries of `g` and of `g⁻¹` are integral. -/
theorem forall_mulVec_mem_integralAdeles_iff {g : GL ι 𝔸ᶠ[R, K]}
    (hg : g ∈ (integralGL K ι).range) {v : ι → 𝔸ᶠ[R, K]} :
    (∀ i, ((g : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ v) i ∈ integralAdeles R K) ↔
      ∀ i, v i ∈ integralAdeles R K :=
  Matrix.GeneralLinearGroup.forall_mulVec_mem_iff hg

/-- If `g = B k` with `k ∈ GL_n(Ô)`, a finite adelic vector has integral coordinates in `g`
exactly when its coordinates in `B` are integral. -/
theorem forall_inv_mulVec_mem_integralAdeles_iff_of_eq_mul {g k : GL ι 𝔸ᶠ[R, K]}
    {B : Matrix ι ι 𝔸ᶠ[R, K]} (hk : k ∈ (integralGL K ι).range)
    (h : (g : Matrix ι ι 𝔸ᶠ[R, K]) = B * k) {v : ι → 𝔸ᶠ[R, K]} :
    (∀ i, ((↑g⁻¹ : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ v) i ∈ integralAdeles R K) ↔
      ∀ i, (B⁻¹ *ᵥ v) i ∈ integralAdeles R K :=
  Matrix.GeneralLinearGroup.forall_inv_mulVec_mem_iff_of_eq_mul hk h

/-- **Integral matrices preserve integral matrices, on the right.** For `g ∈ GL_n(Ô)` and a
rectangular matrix `M`, the product `M g` is integral exactly when `M` is. -/
theorem forall_mul_mem_integralAdeles_iff {g : GL ι 𝔸ᶠ[R, K]} (hg : g ∈ (integralGL K ι).range)
    {m : Type*} {M : Matrix m ι 𝔸ᶠ[R, K]} :
    (∀ i j, (M * (g : Matrix ι ι 𝔸ᶠ[R, K])) i j ∈ integralAdeles R K) ↔
      ∀ i j, M i j ∈ integralAdeles R K := by
  rw [integralGL_def] at hg
  exact Matrix.GeneralLinearGroup.forall_mul_mem_iff hg

/-- **Integral matrices preserve the lattice `Ôⁱ`.** For `g ∈ GL_n(Ô)`, the preimage of the
integral vectors `Ôⁱ` (`piIntegralAdeles R K ι`) under `g` is `Ôⁱ` itself: a vector is integral
exactly when its image under `g` is. -/
theorem comap_piIntegralAdeles_eq_of_mem_range_integralGL {g : GL ι 𝔸ᶠ[R, K]}
    (hg : g ∈ (integralGL K ι).range) :
    (piIntegralAdeles R K ι).comap (g : Matrix ι ι 𝔸ᶠ[R, K]).mulVecLin.toAddMonoidHom =
      piIntegralAdeles R K ι := by
  ext a
  rw [mem_comap_piIntegralAdeles, forall_mulVec_mem_integralAdeles_iff hg,
    mem_piIntegralAdeles]

/-- A matrix in `GL_n(K)` of determinant `1` whose entries are integral at every finite place,
that is whose diagonal images in `𝔸_f` lie in `Ô`, comes from `SL_n(R)`. -/
theorem mem_range_mapGL_of_det_eq_one {γ : GL ι K}
    (hdet : Matrix.GeneralLinearGroup.det γ = 1)
    (hint : ∀ i j, algebraMap K 𝔸ᶠ[R, K] ((γ : Matrix ι ι K) i j) ∈ integralAdeles R K) :
    γ ∈ (Matrix.SpecialLinearGroup.mapGL (n := ι) (R := R) K).range := by
  have hent (i j : ι) : (γ : Matrix ι ι K) i j ∈ (algebraMap R K).range :=
    (algebraMap_mem_integralAdeles_iff (R := R) _).1 (hint i j)
  obtain ⟨σ, hσ⟩ := (Matrix.SpecialLinearGroup.mem_range_map_iff (IsFractionRing.injective R K)
    ⟨(γ : Matrix ι ι K), by simpa using congrArg Units.val hdet⟩).mpr hent
  exact ⟨σ, Units.ext ((Matrix.SpecialLinearGroup.mapGL_coe_matrix σ).trans
    (congrArg Subtype.val hσ))⟩

/-- **`GL_n(K) ∩ GL_n(Ô) = GL_n(R)`**: a matrix of `GL_n(K)` is everywhere integral, together with
its inverse, exactly when it comes from `GL_n(R)`. -/
theorem map_algebraMap_mem_range_integralGL_iff {γ : GL ι K} :
    Matrix.GeneralLinearGroup.map (algebraMap K 𝔸ᶠ[R, K]) γ ∈ (integralGL K ι (R := R)).range ↔
      γ ∈ (Matrix.GeneralLinearGroup.map (n := ι) (algebraMap R K)).range := by
  rw [mem_range_integralGL_iff,
    Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective (IsFractionRing.injective R K)]
  simp only [← map_inv, Matrix.GeneralLinearGroup.map_apply, algebraMap_mem_integralAdeles_iff]

variable (K ι) in
/-- The inclusion `GL_n(Ô) → GL_n(𝔸_f)` is an open embedding, as `Ô ⊆ 𝔸_f` is one. -/
theorem isOpenEmbedding_integralGL : IsOpenEmbedding (integralGL K ι (R := R)) :=
  (isOpen_integralAdeles R K).isOpenEmbedding_subtypeVal.generalLinearGroup_map

variable (K ι) in
/-- The inclusion `GL_n(Ô) → GL_n(𝔸_f)` is continuous. -/
theorem continuous_integralGL : Continuous (integralGL K ι (R := R)) :=
  (isOpenEmbedding_integralGL K ι).continuous

variable (K ι) in
/-- `GL_n(Ô)` is an open subgroup of `GL_n(𝔸_f)`. -/
theorem isOpen_range_integralGL :
    IsOpen ((integralGL K ι (R := R)).range : Set (GL ι 𝔸ᶠ[R, K])) := by
  rw [MonoidHom.coe_range]
  exact (isOpenEmbedding_integralGL K ι).isOpen_range

variable (K ι) in
/-- `GL_n(Ô)` is a compact subgroup of `GL_n(𝔸_f)` when every local integer ring is compact. -/
theorem isCompact_range_integralGL
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    IsCompact ((integralGL K ι (R := R)).range : Set (GL ι 𝔸ᶠ[R, K])) := by
  rw [MonoidHom.coe_range]
  exact isCompact_range (continuous_integralGL K ι)

variable (ι) in
/-- Entrywise membership in the image of a subgroup `H ≤ GL_n(Ô)`, when membership in `H` is a
condition `P` on the matrix entries: integral entries, integral inverse entries, and `P` for the
matrix of entries viewed in `Ô`. -/
theorem mem_map_integralGL_iff {H : Subgroup (GL ι (integralAdeles R K))}
    {P : Matrix ι ι (integralAdeles R K) → Prop} (hH : ∀ h, h ∈ H ↔ P h)
    {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ H.map (integralGL K ι) ↔
      ∃ (hg : ∀ i j, (g : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K),
        (∀ i j, (↑g⁻¹ : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K) ∧
          P (Matrix.of fun i j ↦ ⟨_, hg i j⟩) :=
  Matrix.GeneralLinearGroup.mem_map_map_val_iff hH

/-! ### Components at the finite places -/

/-- The integral projection of a matrix gives its adelic component after inclusion into
the completion. -/
@[simp] theorem map_subtype_map_integralProj (v : HeightOneSpectrum R)
    (g : GL ι (integralAdeles R K)) :
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype
      (GeneralLinearGroup.map (integralProj K v) g) =
    GeneralLinearGroup.map (proj K v) (integralGL K ι g) := by
  apply Units.ext
  ext i j
  simp [GeneralLinearGroup.map_apply]

/-- An invertible adelic matrix lies in the image of the integral general linear group if
and only if every local component belongs to the general linear group of the local integers. -/
theorem mem_range_integralGL_iff_forall_place {g : GL ι (FiniteAdeleRing R K)} :
    g ∈ (integralGL K ι).range ↔ ∀ v : HeightOneSpectrum R,
      GeneralLinearGroup.map (proj K v) g ∈
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range := by
  constructor
  · rintro ⟨g, rfl⟩ v
    exact ⟨GeneralLinearGroup.map (integralProj K v) g, map_subtype_map_integralProj v g⟩
  · intro h
    have he (v : HeightOneSpectrum R) := (GeneralLinearGroup.mem_range_map_subtype_iff
      (v.adicCompletionIntegers K).toSubring).mp (h v)
    rw [mem_range_integralGL_iff]
    constructor <;> intro i j <;> apply mem_integralAdeles.mpr <;> intro v
    · simpa only [GeneralLinearGroup.map_apply, RingHom.coe_coe, proj_apply,
        ValuationSubring.mem_toSubring] using (he v).1 i j
    · simpa only [← map_inv, GeneralLinearGroup.map_apply, RingHom.coe_coe, proj_apply,
        ValuationSubring.mem_toSubring] using (he v).2 i j

/-- **Subgroups of `GL_n(Ô)` given by local conditions are products.** If membership in
`H ≤ GL_n(Ô)` means that the component at every finite place `v` lies in `H_v ≤ GL_n(𝒪_v)`, then
the image of `H` in `GL_n(𝔸_f)` is the product `∏_v H_v` of the images of the `H_v`. -/
theorem map_integralGL_eq_iInf {H : Subgroup (GL ι (integralAdeles R K))}
    {H' : ∀ v : HeightOneSpectrum R, Subgroup (GL ι (v.adicCompletionIntegers K))}
    (hH : ∀ h, h ∈ H ↔ ∀ v, GeneralLinearGroup.map (integralProj K v) h ∈ H' v) :
    H.map (integralGL K ι) =
      ⨅ v, ((H' v).map (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)).comap
        (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K)) := by
  ext g
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  -- both sides are contained in `GL_n(Ô)`, where membership is the hypothesis `hH`
  have key (h : GL ι (integralAdeles R K)) : integralGL K ι h ∈ H.map (integralGL K ι) ↔
      ∀ v, GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K)
        (integralGL K ι h) ∈
          (H' v).map (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) := by
    rw [Subgroup.mem_map_iff_mem (integralGL_injective K ι), hH]
    refine forall_congr' fun v ↦ ?_
    rw [← map_subtype_map_integralProj,
      Subgroup.mem_map_iff_mem (GeneralLinearGroup.map_injective Subtype.val_injective)]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (key h).1 ⟨h, hh, rfl⟩
  · intro h
    obtain ⟨h', rfl⟩ := mem_range_integralGL_iff_forall_place.2 fun v ↦
      Subgroup.map_le_range _ _ (h v)
    exact (key h').2 h

variable (K ι) in
/-- Reduce an integral adelic matrix at each place of the given family. -/
def integralGLResiduePi {σ : Type*} (w : σ → HeightOneSpectrum R) :
    GL ι (integralAdeles R K) →*
      ∀ i, GL ι (IsLocalRing.ResidueField ((w i).adicCompletionIntegers K)) :=
  MonoidHom.pi fun i ↦ GeneralLinearGroup.map
    ((IsLocalRing.residue ((w i).adicCompletionIntegers K)).comp (integralProj K (w i)))

/-- Each component of the family reduction is the residue of the integral projection. -/
@[simp] theorem integralGLResiduePi_apply {σ : Type*} (w : σ → HeightOneSpectrum R)
    (g : GL ι (integralAdeles R K)) (i : σ) :
    integralGLResiduePi K ι w g i = GeneralLinearGroup.map
      (IsLocalRing.residue ((w i).adicCompletionIntegers K))
      (GeneralLinearGroup.map (integralProj K (w i)) g) := (rfl)

/-- An integral matrix `u ∈ GL_n(Ô)` reduces to `1` in the residue field at `v` exactly when every
entry of `u - 1` has valuation `< 1` at `v`. -/
theorem map_residue_comp_integralProj_eq_one_iff {v : HeightOneSpectrum R}
    {u : GL ι (integralAdeles R K)} :
    GeneralLinearGroup.map
        ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp (integralProj K v)) u = 1 ↔
      ∀ i j, Valued.v
        ((((integralGL K ι u : GL ι 𝔸ᶠ[R, K]) : Matrix ι ι 𝔸ᶠ[R, K]) - 1) i j v) < 1 := by
  rw [← MonoidHom.mem_ker, GeneralLinearGroup.mem_ker_map_iff]
  refine forall₂_congr fun i j ↦ ?_
  have hent : ((((u : Matrix ι ι (integralAdeles R K)) - 1) i j : integralAdeles R K) :
      𝔸ᶠ[R, K]) = ((integralGL K ι u : GL ι 𝔸ᶠ[R, K]) - 1 : Matrix ι ι 𝔸ᶠ[R, K]) i j := by
    by_cases hij : i = j <;> simp [hij, integralGL_apply]
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    ← hent, ← coe_integralProj_apply]
  exact Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v

/-- **Almost all components are integral.** The component at `v` of a matrix of `GL_n(𝔸_f)` lies
in the image `GL_n(𝒪_v)` of the general linear group over the local integers for all but finitely
many finite places `v`: the entries of the matrix and of its inverse are integral there. -/
theorem eventually_map_proj_mem_range (g : GL ι 𝔸ᶠ[R, K]) :
    ∀ᶠ v in Filter.cofinite, Matrix.GeneralLinearGroup.map (proj K v).toRingHom g ∈
      (Matrix.GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers K).subtype).range := by
  have hS (v : HeightOneSpectrum R) (x : v.adicCompletion K) :
      x ∈ (v.adicCompletionIntegers K).subtype.range ↔ x ∈ v.adicCompletionIntegers K :=
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩
  have hent (A : Matrix ι ι 𝔸ᶠ[R, K]) :
      ∀ᶠ v in Filter.cofinite, ∀ i j, A i j v ∈ v.adicCompletionIntegers K :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
      (A i j).cofinite_mem_adicCompletionIntegers
  filter_upwards [hent g, hent ↑g⁻¹] with v h₁ h₂
  simpa only [Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective
    (ValuationSubring.subtype_injective _), hS, ← map_inv, Matrix.GeneralLinearGroup.map_apply,
    Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ContinuousAlgHom.coe_coe,
    proj_apply] using And.intro h₁ h₂

/-- **The matrices in a compact set are integral at almost all places**: for a compact subset `C` of
`GL_n(𝔸_f)` and all but finitely many finite places `v`, the component at `v` of every matrix in `C`
lies in `GL_n(𝒪_v)`. -/
theorem eventually_forall_mem_map_proj_mem_range {C : Set (GL ι 𝔸ᶠ[R, K])} (hC : IsCompact C) :
    ∀ᶠ v in Filter.cofinite, ∀ g ∈ C, Matrix.GeneralLinearGroup.map (proj K v).toRingHom g ∈
      (Matrix.GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers K).subtype).range := by
  -- Every `x` has the neighbourhood `x GL_n(Ô)`, on which the components are integral where those
  -- of `x` are; finitely many of these cover `C`.
  refine hC.induction_on (p := fun s ↦ ∀ᶠ v in Filter.cofinite, ∀ g ∈ s,
      Matrix.GeneralLinearGroup.map (proj K v).toRingHom g ∈
        (Matrix.GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers K).subtype).range)
    (by simp) (fun s t hst ht ↦ ht.mono fun v h g hg ↦ h g (hst hg))
    (fun s t hs ht ↦ (hs.and ht).mono fun v h g hg ↦ hg.elim (h.1 g) (h.2 g)) fun x _ ↦ ?_
  have h_open : IsOpen ((x⁻¹ * ·) ⁻¹' (integralGL K ι (R := R)).range : Set (GL ι 𝔸ᶠ[R, K])) :=
    (isOpen_range_integralGL K ι).preimage (continuous_const_mul _)
  have hx : x ∈ ((x⁻¹ * ·) ⁻¹' (integralGL K ι (R := R)).range : Set (GL ι 𝔸ᶠ[R, K])) :=
    ⟨1, by simp⟩
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (h_open.mem_nhds hx),
    (eventually_map_proj_mem_range x).mono fun v hv g hg ↦ ?_⟩
  rw [← mul_inv_cancel_left x g, map_mul]
  exact mul_mem hv (mem_range_integralGL_iff_forall_place.1 hg v)

variable (K ι) in
/-- Assemble a family of local integral matrices `k v ∈ GL_n(𝒪_v)` into a global matrix in
`GL_n(𝔸_f)`: combine them into a matrix over `Ô` via `Matrix.GeneralLinearGroup.piEquiv.symm`
and `integralAdelesEquivPi.symm`, then include it with `integralGL`. -/
def ofLocalIntegralGL :
    (∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K)) →* GL ι 𝔸ᶠ[R, K] :=
  (integralGL K ι).comp
    ((Matrix.GeneralLinearGroup.map (integralAdelesEquivPi K).symm.toRingHom).comp
      (Matrix.GeneralLinearGroup.piEquiv
        (fun v : HeightOneSpectrum R ↦ v.adicCompletionIntegers K)).symm.toMonoidHom)

/-- The component at `v` of `ofLocalIntegralGL K ι k` is `k v`, viewed in `GL_n(K_v)`. -/
@[simp]
theorem map_proj_ofLocalIntegralGL
    (k : ∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K))
    (v : HeightOneSpectrum R) :
    Matrix.GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K)
      (ofLocalIntegralGL K ι k) =
      Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype (k v) :=
  Units.ext <| Matrix.ext fun i j ↦ by
    simp [ofLocalIntegralGL, integralGL_apply, ← coe_integralProj_apply,
      integralProj_integralAdelesEquivPi_symm]

/-- Every matrix assembled from local integral matrices lies in the range of `integralGL`. -/
theorem ofLocalIntegralGL_mem_range_integralGL
    (k : ∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K)) :
    ofLocalIntegralGL K ι k ∈ (integralGL K ι).range :=
  ⟨_, rfl⟩

section LocalSubgroups

variable (U V : ∀ v : HeightOneSpectrum R, Subgroup (GL ι (v.adicCompletionIntegers K)))

/-- An integral matrix belongs to the product of the local subgroups exactly when
its integral projections belong to those subgroups. -/
theorem integralGL_mem_iInf_iff {g : GL ι (integralAdeles R K)} :
    integralGL K ι g ∈ (⨅ v, ((U v).map
      (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)).comap
        (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K))) ↔
      ∀ v, GeneralLinearGroup.map (integralProj K v) g ∈ U v := by
  rw [← map_integralGL_eq_iInf (H := ⨅ v, (U v).comap (GeneralLinearGroup.map (integralProj K v)))
    (by simp only [Subgroup.mem_iInf, Subgroup.mem_comap, implies_true]),
    Subgroup.mem_map_iff_mem (integralGL_injective K ι)]
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]

/-- Inclusion of products of integral local subgroups is detected on each factor. -/
theorem iInf_comap_map_le_iff :
    (⨅ v, ((U v).map (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)).comap
      (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K))) ≤
    (⨅ v, ((V v).map (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)).comap
      (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K))) ↔ ∀ v, U v ≤ V v := by
  rw [le_iInf_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← Subgroup.map_le_iff_le_comap, map_proj_iInf,
    Subgroup.map_le_map_iff_of_injective (GeneralLinearGroup.map_injective Subtype.val_injective)]

/-- Assembling a product of integral local subgroups gives exactly the adelic matrices
whose components belong to the images of those subgroups. -/
theorem map_pi_ofLocalIntegralGL :
    (Subgroup.pi Set.univ U).map (ofLocalIntegralGL K ι) =
      ⨅ v, ((U v).map (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)).comap
        (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K)) := by
  ext g
  rw [Subgroup.mem_map]
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  constructor
  · rintro ⟨k, hk, rfl⟩ v
    rw [map_proj_ofLocalIntegralGL]
    exact Subgroup.mem_map_of_mem _ ((Subgroup.mem_pi _).mp hk v (Set.mem_univ v))
  · intro h
    simp only [Subgroup.mem_map] at h
    choose k hk he using h
    refine ⟨k, (Subgroup.mem_pi _).mpr fun v _ ↦ hk v, generalLinearGroup_ext fun v ↦ ?_⟩
    rw [AlgHom.toRingHom_eq_coe, ContinuousAlgHom.toAlgHom_toRingHom,
      map_proj_ofLocalIntegralGL, he v]

end LocalSubgroups

/-- If every entry of `g ∈ GL_n(𝔸_f)` is integral at a finite place `v`, then the determinant of
any saturating matrix `u` of `g` is a local unit at `v`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.valued_det_apply_eq_one_of_forall_mem
    {g u : GL ι 𝔸ᶠ[R, K]} (hu : Matrix.GeneralLinearGroup.IsSaturating (integralAdeles R K) g u)
    {v : HeightOneSpectrum R}
    (hg : ∀ i j, ((g : Matrix ι ι 𝔸ᶠ[R, K]) i j) v ∈ v.adicCompletionIntegers K) :
    Valued.v ((Matrix.GeneralLinearGroup.det u : 𝔸ᶠ[R, K]) v) = 1 := by
  let f : 𝔸ᶠ[R, K] →+* v.adicCompletion K := proj K v
  have hf (x : 𝔸ᶠ[R, K]) : f x = x v := proj_apply v x
  -- Fix the `Algebra ℤ` instance on `v.adicCompletion K` to `Ring.toIntAlgebra` so
  -- `subalgebraOfSubring` and `IsSaturating` agree instead of synthesizing
  -- `HeightOneSpectrum.instAlgebraAdicCompletion`.
  let : Algebra ℤ (v.adicCompletion K) := Ring.toIntAlgebra _
  let S := subalgebraOfSubring (v.adicCompletionIntegers K).toSubring
  have hu' : Matrix.GeneralLinearGroup.IsSaturating S
      (Matrix.GeneralLinearGroup.map f g) (Matrix.GeneralLinearGroup.map f u) :=
    hu.map f fun x hx ↦ by
      rw [hf, mem_subalgebraOfSubring]
      exact mem_integralAdeles.1 hx v
  have hg' : ((Matrix.GeneralLinearGroup.map f g : GL ι (v.adicCompletion K)) :
      Matrix ι ι (v.adicCompletion K)) ∈ S.matrix :=
    Subalgebra.mem_matrix.2 fun i j ↦ by
      rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, hf, mem_subalgebraOfSubring]
      exact hg i j
  obtain ⟨k, hk⟩ := (Matrix.GeneralLinearGroup.isSaturating_one_of_mem hg').exists_eq_mul_map hu'
  rw [one_mul] at hk
  let e : S →+* v.adicCompletionIntegers K :=
    S.val.toRingHom.codRestrict (v.adicCompletionIntegers K) fun x ↦
      mem_subalgebraOfSubring.1 x.property
  rw [← hf, ← Matrix.GeneralLinearGroup.val_det_map, hk, Matrix.GeneralLinearGroup.val_det_map]
  exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 (k.det.isUnit.map e)

end IsDedekindDomain.FiniteAdeleRing

namespace IsDedekindDomain.HeightOneSpectrum

/-- A matrix `x ∈ GL_1(K_v)` lies in `GL_1(𝒪_v)` exactly when its determinant has valuation `1`. -/
theorem mem_range_map_adicCompletionIntegers_iff_valued_det_eq_one
    {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Fintype ι] [DecidableEq ι] [Unique ι] {v : HeightOneSpectrum R}
    {x : GL ι (v.adicCompletion K)} :
    x ∈ (GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers K).subtype).range ↔
      Valued.v (GeneralLinearGroup.det x : v.adicCompletion K) = 1 := by
  rw [GeneralLinearGroup.mem_range_map_iff_det_mem_range]
  exact (SetLike.ext_iff.1 (Submonoid.range_units_map_subtype
    (v.adicCompletionIntegers K).toSubmonoid) _).trans
      adicCompletionIntegers.mem_units_iff_valued_eq_one

end IsDedekindDomain.HeightOneSpectrum
