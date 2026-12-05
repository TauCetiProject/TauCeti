/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RepresentationTheory.GroupAlgebra.TieIdeal
public import TauCeti.RepresentationTheory.GroupAlgebra.TraceIdeal
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.Charpoly.Family
import TauCeti.LinearAlgebra.Matrix.Charpoly.Ribet
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Ideal
import TauCeti.RepresentationTheory.GroupAlgebra.MatrixCoordinates

/-!
# Ribet's element for a matrix of tied rows

Let `O` be a commutative ring, `L` a commutative `O`-algebra, `G` a monoid and
`u x : O[G] →ₐ[O] Matrix σ σ O` (`x ∈ Y`) a family of representations. Let `S` be an `O`-subalgebra
of the functions `Y → L` containing, as functions of `x`, the coefficients of the characteristic
polynomials of the `u x g` for `g ∈ G`, and let `𝒥` be an `S`-submodule of the functions `Y → L`.
A row of elements of `O[G]` is *tied* to `y ∈ O[G]^N` modulo `ρ₀ ∈ O[G]` when its product with `y`
lies in `𝔞 + I ρ₀`, where `I` is the left ideal spanned by the entries of `y` and `𝔞` is the left
ideal spanned by the `w` such that `x ↦ tr u x (w g)` lies in `𝒥` for every `g ∈ G`.

`TauCeti.exists_ribet_element_of_tied_rows` shows that for a square matrix `B` of tied rows and
every `ρ₁ ∈ O[G]`, a single `f ∈ S` multiplies the functions `x ↦ det u x w` (`w ∈ I`) into `𝒥`,
and takes the value `det (u x B) * tr u x ρ₁` at every `x` with `u x (ρ₁ ρ₀) = 0`; here
`det (u x B)` is the determinant of the block matrix `(u x (B i j))_{i,j}`.

`TauCeti.exists_ribet_element_of_tied_rows_of_blocks` is the form used in Ribet's method: on a set
`𝓧 ⊆ Y` where every `u x` is the block sum of a representation `ψ x` and of characters `η t`, with
`ρ₁` killed by `ψ x` and by every `η t` but `η t₀`, on which it is `μ₀`, and `η t₀ ρ₀ = 0`, the
element `f` takes at `x ∈ 𝓧` the value `μ₀ * det (ψ x B) * ∏ t, det (η t B)`.
`TauCeti.exists_ribet_element_sum_of_tied_rows_of_blocks` glues these elements: given `k ∈ O[G]`
acting as `0` on the blocks and as `1` on the characters, square matrices `B₀` and `M m` of tied
rows and weights `c m`, one `f` takes at `x ∈ 𝓧` the value
`∑ m, c m * (μ₀ * det (ψ x B₀) * ∏ t, det (η t (M m)))`, reading the block on `B₀` and the
characters on the `M m`.

## Ribet's lemma to first order: the gluing

Over `R_J = O[X_j : j ∈ J]`, let `u x g` (`x ∈ Y`, `g ∈ G`) be matrices over `O` with coordinates
`z g` in the `u x (gen i) - 1`, extended to algebra maps `U x : R_J[G] → M_σ(R_J)`, and let `S`,
`𝒥` be an algebra and a module of families `Y → L[X_j]` such that `𝒥` is a trace ideal
(`TauCeti.IsTraceIdeal`) for the `u x g` read over `L`.

* `TauCeti.exists_sum_mul_eq_add_mul_of_mem_tiedRows`: the tied rows
  (`TauCeti.MonoidAlgebra.tiedRows`) satisfy the row hypothesis of Ribet's element. This combines
  `TauCeti.IsTraceIdeal.tieIdeal_le` (in `TauCeti.RepresentationTheory.GroupAlgebra.TraceIdeal`):
  every element of the tie ideal (`TauCeti.tieIdeal`) of the `U x` for `ρ₀` is an element of the
  left ideal spanned by the `w` whose trace families `x ↦ tr U x (w g)` lie in `𝒥`, plus `r ρ₀`
  for some `r` in the augmentation ideal, with
  `TauCeti.exists_mem_span_forall_map_eq_sub_augmentation` (in
  `TauCeti.RepresentationTheory.GroupAlgebra.MatrixCoordinates`): every `v ∈ R_J[G]` acts under
  the `U x` as an element of the left ideal spanned by the `gen i - 1`, plus its augmentation.
* `TauCeti.exists_ribet_element_sum_of_isTraceIdeal`: suppose that on a finite `𝓧 ⊆ Y` every
  `U x` is the block sum of `ψ x` and of characters `η t` with `η t₀` trivial, and that some
  `γ x` acts on `ψ x` by a scalar `y x ∈ O` with `y x - 1` a unit and trivially on the characters.
  Let `q₀ ∈ R_J[G]` act as `μ₀` on `η t₀` and as `0` on the other characters, let `B₀` and `M m`
  be square matrices of rows tied for the tie ideal of the tied normalizer
  (`TauCeti.tiedNormalizer`) of `(γ', a', c₁)`, and let `c m ∈ R_J`. Then some `f ∈ S` multiplies
  every family `x ↦ det (∑_g θ_g (u x g - 1))`, `θ : G →₀ O`, read over `L`, into `𝒥`, and takes
  at `x ∈ 𝓧` the value `∑ m, c m * (μ₀ * det (ψ x B₀) * ∏ t, det (η t (M m)))`, read over `L`.

## Implementation notes

The family `u` is one representation `ρ` of `S[G]` over the ring of functions `Y → L`, built
from `TauCeti.familyMatrixRep`, whose characteristic polynomials have coefficients in `S` by
Amitsur's theorem (`TauCeti.charpoly_coeff_lift_mem`), since they do on the elements of `G`.
Ribet's polynomial (`AlgHom.exists_ribet_polynomial`) for `ρ`, with the two-sided ideal
`TauCeti.traceIdeal ρ 𝒥` of the elements whose traces against `S[G]` lie in `𝒥`, gives
`P ∈ S[X]`, and `f` is the trace of `ρ (ρ₁ P(ρ₀))`.

The element of `R_J[G]` acting as `0` on the blocks and as `1` on the characters is the product,
over `x ∈ 𝓧`, of the `(y x - 1)⁻¹ (y x - γ x)`
(`TauCeti.exists_forall_map_eq_zero_and_forall_map_eq_one`). To apply Ribet's element over the
base `R_J`, the algebra `S` and the module `𝒥` are viewed over `R_J`, which acts on `L[X_j]`
through `MvPolynomial.map` (`MvPolynomial.algebraMvPolynomial`).

## References

* K. A. Ribet, *A modular construction of unramified p-extensions of `ℚ(μ_p)`*, Invent. Math.
  **34** (1976), 151–162.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Chapter 1.

## Provenance

The statement and the route through a representation of `S[G]` follow
`New.Selmer.exists_ribet_element_of_tied_rows` (file
`src/New/Congruences/FirstOrder/RibetMethod.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). The gluing follows
`New.Selmer.exists_traceIdeal_multiplier_eq_sum_det` and
`New.Selmer.exists_mulVec_eq_add_mul_of_mem_tiedRows` (file
`src/New/Congruences/FirstOrder/RibetLemma.lean`); its steps on the generators, the characters and
the tie ideal are in `TauCeti.RepresentationTheory.GroupAlgebra.MatrixCoordinates` and
`TauCeti.RepresentationTheory.GroupAlgebra.TraceIdeal`. Here the representations enter through
algebra maps `U x` on `R_J[G]` characterized on `G`, the gluing over a general base
(`TauCeti.exists_ribet_element_sum_of_tied_rows_of_blocks`) is separated from the reading over
`R_J`, and the coordinates of `u x g - 1` are used directly instead of rows over `R_J[G]`.
-/

public section

open Matrix Polynomial MonoidAlgebra

namespace TauCeti

variable {O L Y G σ N : Type*} [CommRing O] [CommRing L] [Algebra O L] [Monoid G]
  [Fintype σ] [DecidableEq σ] [Fintype N] [DecidableEq N]

/-- The family `u` as one representation of `O[G]` over the ring of functions `Y → L`. -/
private noncomputable def familyAlgHom (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O) :
    MonoidAlgebra O G →ₐ[O] Matrix σ σ (Y → L) :=
  lift O _ G (familyMatrixRep fun x ↦ (u x : MonoidAlgebra O G →* Matrix σ σ O).comp (of O G))

@[simp]
private theorem familyAlgHom_apply (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (r : MonoidAlgebra O G) (i j : σ) (x : Y) :
    familyAlgHom (L := L) u r i j x = algebraMap O L (u x r i j) := by
  rw [familyAlgHom, lift_familyMatrixRep_apply, ← lift_unique']

private theorem trace_familyAlgHom (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (r : MonoidAlgebra O G) :
    (familyAlgHom (L := L) u r).trace = fun x ↦ algebraMap O L (u x r).trace := by
  simp only [familyAlgHom, trace_lift_familyMatrixRep, ← lift_unique']

private theorem det_familyAlgHom (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (r : MonoidAlgebra O G) :
    (familyAlgHom (L := L) u r).det = fun x ↦ algebraMap O L (u x r).det := by
  simp only [familyAlgHom, det_lift_familyMatrixRep, ← lift_unique']

private theorem charpoly_familyAlgHom_coeff (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (r : MonoidAlgebra O G) (k : ℕ) :
    (familyAlgHom (L := L) u r).charpoly.coeff k =
      fun x ↦ algebraMap O L ((u x r).charpoly.coeff k) := by
  simp only [familyAlgHom, charpoly_coeff_lift_familyMatrixRep, ← lift_unique']

/-- The family `u` as one representation of `S[G]` over the ring of functions `Y → L`. -/
private noncomputable def familyLift (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L)) : MonoidAlgebra S G →ₐ[S] Matrix σ σ (Y → L) :=
  MonoidAlgebra.lift S (Matrix σ σ (Y → L)) G
    ((familyAlgHom (L := L) u : MonoidAlgebra O G →* Matrix σ σ (Y → L)).comp (of O G))

private theorem familyLift_mapRingHom (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L)) (r : MonoidAlgebra O G) :
    familyLift u S (mapRingHom G (algebraMap O S) r) = familyAlgHom u r := by
  have : ((familyLift u S).restrictScalars O).comp (mapAlgHom G (Algebra.ofId O S)) =
      familyAlgHom u :=
    algHom_ext (fun g ↦ by simp [familyLift]) (Subsingleton.elim _ _)
  exact congr($this r)

/-- The characteristic polynomials of `familyLift u S` have coefficients in `S`, by Amitsur's
theorem, since those of the elements of `G` do. -/
private theorem familyLift_charpoly_coeff_mem (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L))
    (hS : ∀ (g : G) (k : ℕ), (fun x ↦ algebraMap O L ((u x (single g 1)).charpoly.coeff k)) ∈ S)
    (a : MonoidAlgebra S G) (k : ℕ) :
    (familyLift u S a).charpoly.coeff k ∈ (algebraMap S (Y → L)).range := by
  rw [familyLift, RingHom.mem_range, ← Set.mem_range, ← Algebra.mem_bot]
  refine charpoly_coeff_lift_mem (fun g k ↦ Algebra.mem_bot.2 (Set.mem_range.2 ?_)) a k
  exact ⟨⟨_, hS g k⟩, by simp [charpoly_familyAlgHom_coeff]⟩

/-- The left ideal spanned by the `w` whose traces `x ↦ tr u x (w g)` lie in `𝒥` maps into the
trace ideal of `𝒥` along `familyLift u S`. -/
private theorem mapRingHom_mem_traceIdeal (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L)) (𝒥 : Submodule S (Y → L)) {a : MonoidAlgebra O G}
    (ha : a ∈ Submodule.span (MonoidAlgebra O G)
      {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥}) :
    mapRingHom G (algebraMap O S) a ∈ traceIdeal (familyLift u S) 𝒥.toAddSubgroup := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add a a' _ _ ha ha' => simpa using TwoSidedIdeal.add_mem _ ha ha'
  | smul c a _ ha => simpa using TwoSidedIdeal.mul_mem_left _ _ _ ha
  | mem w hw =>
    refine mem_traceIdeal.2 fun s ↦ ?_
    induction s using MonoidAlgebra.induction_on with
    | of g =>
      have : of S G g = mapRingHom G (algebraMap O S) (single g 1) := by simp
      rw [this, ← map_mul, familyLift_mapRingHom, trace_familyAlgHom]
      exact hw g
    | add s s' hs hs' => simpa [mul_add] using add_mem hs hs'
    | smul c s hs => simpa using 𝒥.smul_mem c hs

/-- Where `ρ₁ ρ₀` acts as `0`, `ρ₁ P(ρ₀)` acts with the trace of `P(0) ρ₁`. -/
private theorem trace_familyLift_mul_aeval_apply (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L)) (ρ₀ ρ₁ : MonoidAlgebra O G) (P : (↥S)[X]) {x : Y}
    (hx : u x (ρ₁ * ρ₀) = 0) :
    (familyLift u S (mapRingHom G (algebraMap O S) ρ₁ *
        aeval (mapRingHom G (algebraMap O S) ρ₀) P)).trace x =
      (P.coeff 0 : Y → L) x * algebraMap O L (u x ρ₁).trace := by
  set ι := mapRingHom G (algebraMap O S)
  have hsplit : ι ρ₁ * aeval (ι ρ₀) P = ι (ρ₁ * ρ₀) * aeval (ι ρ₀) P.divX + P.coeff 0 • ι ρ₁ := by
    conv_lhs => rw [← P.X_mul_divX_add]
    simp only [map_add, map_mul, aeval_X, aeval_C, mul_add, mul_assoc, Algebra.smul_def]
    rw [Algebra.commutes]
  have h0 : (familyAlgHom u (ρ₁ * ρ₀) * familyLift u S (aeval (ι ρ₀) P.divX)).trace x = 0 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply,
      familyAlgHom_apply, hx, Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
  rw [hsplit, map_add, map_mul, map_smul, familyLift_mapRingHom, familyLift_mapRingHom]
  simp [-map_mul, h0, trace_familyAlgHom, Subalgebra.smul_def]

/-- At a point `x`, the determinant of the block matrix of `B` along `familyLift u S` is that of
the block matrix of `B` along `u x`. -/
private theorem det_comp_map_familyLift_apply (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L)) (B : Matrix N N (MonoidAlgebra O G)) (x : Y) :
    (comp N N σ σ (Y → L) ((B.map (mapRingHom G (algebraMap O S))).map (familyLift u S))).det x =
      algebraMap O L (comp N N σ σ O (B.map (u x))).det := by
  have h := RingHom.map_det (Pi.evalRingHom (fun _ : Y ↦ L) x)
    (comp N N σ σ (Y → L) ((B.map (mapRingHom G (algebraMap O S))).map (familyLift u S)))
  rw [Pi.evalRingHom_apply] at h
  rw [h, RingHom.map_det]
  congr 1
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [familyLift_mapRingHom]

/-- **Ribet's element for a matrix of tied rows.** Let `u x : O[G] →ₐ[O] Matrix σ σ O` (`x ∈ Y`) be
representations and `S` an `O`-subalgebra of the functions `Y → L` containing the functions
`x ↦` coefficients of the characteristic polynomial of `u x g`, for `g ∈ G`. Let `𝒥` be an
`S`-submodule of the functions `Y → L`, `I` the left ideal spanned by `y : N → O[G]`, `𝔞` the left
ideal spanned by the `w` such that `x ↦ tr u x (w g)` lies in `𝒥` for every `g ∈ G`, and `B` a
square matrix with `(B *ᵥ y) i ∈ 𝔞 + I ρ₀` for every `i`. Then for every `ρ₁` some `f ∈ S` has
`f * (x ↦ det u x w) ∈ 𝒥` for every `w ∈ I`, and at every `x` with `u x (ρ₁ * ρ₀) = 0`, `f x` is
the determinant of the block matrix `(u x (B i j))_{i,j}` times the trace of `u x ρ₁`. -/
theorem exists_ribet_element_of_tied_rows (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L))
    (hS : ∀ (g : G) (k : ℕ), (fun x ↦ algebraMap O L ((u x (single g 1)).charpoly.coeff k)) ∈ S)
    (𝒥 : Submodule S (Y → L)) (y : N → MonoidAlgebra O G) (ρ₀ ρ₁ : MonoidAlgebra O G)
    (B : Matrix N N (MonoidAlgebra O G))
    (hB : ∀ i, ∃ a ∈ Submodule.span (MonoidAlgebra O G)
        {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ Submodule.span (MonoidAlgebra O G) (Set.range y), (B *ᵥ y) i = a + z * ρ₀) :
    ∃ f ∈ S, (∀ w ∈ Submodule.span (MonoidAlgebra O G) (Set.range y),
        f * (fun x ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x, u x (ρ₁ * ρ₀) = 0 →
        f x = algebraMap O L ((comp N N σ σ O (B.map (u x))).det * (u x ρ₁).trace) := by
  let ρ := familyLift u S
  let ι := mapRingHom G (algebraMap O S)
  have hchar := familyLift_charpoly_coeff_mem u S hS
  let 𝔞 : TwoSidedIdeal (MonoidAlgebra S G) := traceIdeal ρ 𝒥.toAddSubgroup
  -- `ι` maps the left ideal spanned by `y` into the left ideal spanned by `ι ∘ y`.
  have hspan {w : MonoidAlgebra O G} (hw : w ∈ Submodule.span (MonoidAlgebra O G) (Set.range y)) :
      ι w ∈ Submodule.span (MonoidAlgebra S G) (Set.range (ι ∘ y)) := by
    have h := Ideal.mem_map_of_mem ι (I := Ideal.span (Set.range y)) hw
    rwa [Ideal.map_span, ← Set.range_comp] at h
  have hrows (i : N) : ∃ a ∈ 𝔞, ∃ z ∈ Submodule.span (MonoidAlgebra S G) (Set.range (ι ∘ y)),
      (B.map ι *ᵥ ι ∘ y) i = a + z * ι ρ₀ := by
    obtain ⟨a, ha, z, hz, h⟩ := hB i
    refine ⟨ι a, mapRingHom_mem_traceIdeal u S 𝒥 ha, ι z, hspan hz, ?_⟩
    rw [← RingHom.map_mulVec, h, map_add, map_mul]
  have htop : Submodule.span S {w : MonoidAlgebra S G |
      ∀ k, (ρ w).charpoly.coeff k ∈ (algebraMap S (Y → L)).range} = ⊤ :=
    eq_top_iff.2 fun w _ ↦ Submodule.subset_span (hchar w)
  -- Elaborating the polynomial of Ribet's method in one step is slow, so `hP` is stated first.
  have hP := AlgHom.exists_ribet_polynomial (R := S) (L := Y → L) (Λ := MonoidAlgebra S G)
    (N := N) ρ
  obtain ⟨P, hP0, -, htr, hδ⟩ := hP htop 𝔞 (fun _ ↦ mem_traceIdeal_of_map_eq_zero _) (ι ∘ y)
    (ι ρ₀) (B.map ι) hrows
  -- `f` is the trace of `ρ (ρ₁ P(ρ₀))`.
  obtain ⟨c, hc⟩ := htr (ι ρ₁)
  rw [Subalgebra.algebraMap_apply] at hc hP0
  refine ⟨c, c.property, fun w hw ↦ ?_, fun x hx ↦ ?_⟩
  · -- `det (u x w)` is the scalar `D` of `S` with `ρ (v * ι w) = D` for some `v`.
    obtain ⟨v, D, hD, hv, -⟩ :=
      AlgHom.exists_mul_eq_smul_one_of_charpoly_coeff_mem_range ρ (hchar (ι w))
    obtain ⟨a, ha, hDa⟩ := hδ (ι ρ₁) D ⟨v * ι w, Submodule.smul_mem _ v (hspan hw),
      by rw [map_mul, hv, Algebra.algebraMap_eq_smul_one]⟩
    have hdet : (fun x ↦ algebraMap O L (u x w).det) = algebraMap S (Y → L) D := by
      rw [← hD, familyLift_mapRingHom, det_familyAlgHom]
    rw [hdet, mul_comm, hc, hDa]
    exact trace_mem_of_mem_traceIdeal ha
  · rw [hc, trace_familyLift_mul_aeval_apply u S ρ₀ ρ₁ P hx, coeff_zero_eq_eval_zero, hP0,
      det_comp_map_familyLift_apply, map_mul]

/-- **Ribet's element for a matrix of tied rows, on block points.** In the setting of
`TauCeti.exists_ribet_element_of_tied_rows`, suppose that on a set `𝓧 ⊆ Y` every `u x` is, after
reindexing along `e : r ⊕ T ≃ σ`, the block sum of a representation `ψ x` and of characters `η t`,
that `ψ x ρ₁ = 0`, that `η t ρ₁` is `μ₀` for `t = t₀` and `0` otherwise, and that `η t₀ ρ₀ = 0`.
Then some `f ∈ S` has `f * (x ↦ det u x w) ∈ 𝒥` for every `w` in the left ideal spanned by `y`,
and `f x = μ₀ * det (ψ x B) * ∏ t, det (η t B)` for every `x ∈ 𝓧`, where `det (ψ x B)` is the
determinant of the block matrix `(ψ x (B i j))_{i,j}`. -/
theorem exists_ribet_element_of_tied_rows_of_blocks {r T : Type*} [Fintype r] [DecidableEq r]
    [Fintype T] [DecidableEq T] {e : r ⊕ T ≃ σ} (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L))
    (hS : ∀ (g : G) (k : ℕ), (fun x ↦ algebraMap O L ((u x (single g 1)).charpoly.coeff k)) ∈ S)
    (𝒥 : Submodule S (Y → L)) (y : N → MonoidAlgebra O G) (ρ₀ ρ₁ : MonoidAlgebra O G)
    (B : Matrix N N (MonoidAlgebra O G))
    (hB : ∀ i, ∃ a ∈ Submodule.span (MonoidAlgebra O G)
        {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ Submodule.span (MonoidAlgebra O G) (Set.range y), (B *ᵥ y) i = a + z * ρ₀)
    {𝓧 : Set Y} (ψ : 𝓧 → MonoidAlgebra O G →ₐ[O] Matrix r r O)
    (η : T → MonoidAlgebra O G →ₐ[O] O)
    (hu : ∀ (x : 𝓧) (w : MonoidAlgebra O G),
      u x w = reindex e e (fromBlocks (ψ x w) 0 0 (diagonal fun t ↦ η t w)))
    (hψ : ∀ x : 𝓧, ψ x ρ₁ = 0) (t₀ : T) {μ₀ : O} (hη₁ : ∀ t, η t ρ₁ = if t = t₀ then μ₀ else 0)
    (hη₀ : η t₀ ρ₀ = 0) :
    ∃ f ∈ S, (∀ w ∈ Submodule.span (MonoidAlgebra O G) (Set.range y),
        f * (fun x ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x : 𝓧, f x = algebraMap O L
        (μ₀ * (comp N N r r O (B.map (ψ x))).det * ∏ t, (B.map (η t)).det) := by
  obtain ⟨f, hf, hJ, hval⟩ := exists_ribet_element_of_tied_rows u S hS 𝒥 y ρ₀ ρ₁ B hB
  refine ⟨f, hf, hJ, fun x ↦ ?_⟩
  have hη (t : T) : η t (ρ₁ * ρ₀) = 0 := by
    rw [map_mul, hη₁]
    split_ifs with ht
    · rw [ht, hη₀, mul_zero]
    · rw [zero_mul]
  have hzero : u x (ρ₁ * ρ₀) = 0 := by
    simp [hu, hη, hψ]
  have htrace : (u x ρ₁).trace = μ₀ := by
    rw [hu, trace_reindex_self]
    simp [hψ, hη₁, Matrix.trace_fromBlocks]
  rw [hval x hzero, htrace, det_comp_map_of_eq_reindex_fromBlocks_diagonal B (hu x), mul_comm,
    mul_assoc]

/-- **Gluing Ribet's elements.** In the setting of
`TauCeti.exists_ribet_element_of_tied_rows_of_blocks`, let `k ∈ O[G]` act as `0` on every block
`ψ x` and as `1` on every character `η t`, and let `q₀ ∈ O[G]` act as `μ₀` on `η t₀` and as `0` on
the other characters. Let `B₀` and the `M m` (`m ∈ I`) be square matrices whose rows are tied as
in that theorem, and `c m ∈ O` weights. Then some `f ∈ S` has `f * (x ↦ det u x w) ∈ 𝒥` for every
`w` in the left ideal spanned by `y`, and at every `x ∈ 𝓧` takes the value
`∑ m, c m * (μ₀ * det (ψ x B₀) * ∏ t, det (η t (M m)))`: the block is read on `B₀` and the
characters on the `M m`. -/
theorem exists_ribet_element_sum_of_tied_rows_of_blocks {r T I : Type*} [Fintype r]
    [DecidableEq r] [Fintype T] [DecidableEq T] [Fintype I] {e : r ⊕ T ≃ σ}
    (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O) (S : Subalgebra O (Y → L))
    (hS : ∀ (g : G) (k : ℕ), (fun x ↦ algebraMap O L ((u x (single g 1)).charpoly.coeff k)) ∈ S)
    (𝒥 : Submodule S (Y → L)) (y : N → MonoidAlgebra O G) (ρ₀ : MonoidAlgebra O G)
    {𝓧 : Set Y} (ψ : 𝓧 → MonoidAlgebra O G →ₐ[O] Matrix r r O)
    (η : T → MonoidAlgebra O G →ₐ[O] O)
    (hu : ∀ (x : 𝓧) (w : MonoidAlgebra O G),
      u x w = reindex e e (fromBlocks (ψ x w) 0 0 (diagonal fun t ↦ η t w)))
    (t₀ : T) (hη₀ : η t₀ ρ₀ = 0) {k : MonoidAlgebra O G} (hkψ : ∀ x : 𝓧, ψ x k = 0)
    (hkη : ∀ t, η t k = 1) {q₀ : MonoidAlgebra O G} {μ₀ : O}
    (hq₀ : ∀ t, η t q₀ = if t = t₀ then μ₀ else 0) (B₀ : Matrix N N (MonoidAlgebra O G))
    (hB₀ : ∀ i, ∃ a ∈ Submodule.span (MonoidAlgebra O G)
        {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ Submodule.span (MonoidAlgebra O G) (Set.range y), (B₀ *ᵥ y) i = a + z * ρ₀)
    (c : I → O) (M : I → Matrix N N (MonoidAlgebra O G))
    (hM : ∀ m i, ∃ a ∈ Submodule.span (MonoidAlgebra O G)
        {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ Submodule.span (MonoidAlgebra O G) (Set.range y), (M m *ᵥ y) i = a + z * ρ₀) :
    ∃ f ∈ S, (∀ w ∈ Submodule.span (MonoidAlgebra O G) (Set.range y),
        f * (fun x ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x : 𝓧, f x = algebraMap O L (∑ m, c m *
        (μ₀ * (comp N N r r O (B₀.map (ψ x))).det * ∏ t, ((M m).map (η t)).det)) := by
  -- For each `m`, the matrix `(1 - k) B₀ + k M m` has tied rows; it is `B₀` on the blocks and
  -- `M m` on the characters, and Ribet's element for it with `ρ₁ = k q₀` is `f m`.
  have hrows (m : I) (i : N) : ∃ a ∈ Submodule.span (MonoidAlgebra O G)
      {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ Submodule.span (MonoidAlgebra O G) (Set.range y),
        (((1 - k) • B₀ + k • M m) *ᵥ y) i = a + z * ρ₀ := by
    obtain ⟨a, ha, z, hz, h⟩ := hB₀ i
    obtain ⟨a', ha', z', hz', h'⟩ := hM m i
    refine ⟨(1 - k) * a + k * a', add_mem (Submodule.smul_mem _ _ ha)
      (Submodule.smul_mem _ _ ha'), (1 - k) * z + k * z', add_mem (Submodule.smul_mem _ _ hz)
      (Submodule.smul_mem _ _ hz'), ?_⟩
    have hcomb : (((1 - k) • B₀ + k • M m) *ᵥ y) i = (1 - k) * (B₀ *ᵥ y) i + k * (M m *ᵥ y) i := by
      simp [add_mulVec, smul_mulVec]
    rw [hcomb, h, h']
    noncomm_ring
  have hψ₁ (x : 𝓧) : ψ x (k * q₀) = 0 := by rw [map_mul, hkψ, zero_mul]
  have hη₁ (t : T) : η t (k * q₀) = if t = t₀ then μ₀ else 0 := by rw [map_mul, hkη, one_mul, hq₀]
  choose f hfS hf𝒥 hf using fun m ↦ exists_ribet_element_of_tied_rows_of_blocks u S hS 𝒥 y ρ₀
    (k * q₀) ((1 - k) • B₀ + k • M m) (hrows m) ψ η hu hψ₁ t₀ hη₁ hη₀
  refine ⟨∑ m, c m • f m, sum_mem fun m _ ↦ S.smul_mem (hfS m) (c m), fun v hv ↦ ?_, fun x ↦ ?_⟩
  · rw [Finset.sum_mul]
    exact sum_mem fun m _ ↦ by
      simpa only [smul_mul_assoc] using 𝒥.smul_of_tower_mem (c m) (hf𝒥 m v hv)
  · have hblock (m : I) : ((1 - k) • B₀ + k • M m).map (ψ x) = B₀.map (ψ x) := by
      ext i j
      simp [hkψ]
    have hchar (m : I) (t : T) :
        (((1 - k) • B₀ + k • M m).map (η t)).det = ((M m).map (η t)).det := by
      congr 1
      ext i j
      simp [hkη]
    rw [Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.smul_apply, hf m x, hblock]
    simp only [hchar, Algebra.smul_def, map_mul]

/-! ### Ribet's element for tied rows over `R_J = O[X_j]` -/

section FirstOrder

variable {O L Y G J K σ ι : Type*} [CommRing O] [CommRing L] [Algebra O L] [Monoid G]
  [Fintype σ] [DecidableEq σ] {S : Subalgebra O (Y → MvPolynomial J L)}
  {𝒥 : Submodule S (Y → MvPolynomial J L)} {u : Y → G → Matrix σ σ O} {p : O} {κ : K → J}
  {τ φ : K → G} {ε : J → Polynomial O}
  {U : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] Matrix σ σ (MvPolynomial J O)}

/-- **Tied rows against a trace ideal.** In the setting of `TauCeti.IsTraceIdeal.tieIdeal_le`, let
`z g` give coordinates of every `u x g - 1` in the `u x (gen i) - 1`. If the row `r` is tied for the
`gen i` and the tie ideal for `ρ₀`, then `∑ i, r i (gen i - 1)` is the sum of an element of the
left ideal spanned by the `w` whose trace families, read over `L`, lie in `𝒥`, and of `c ρ₀` for
some `c` in the left ideal spanned by the `gen i - 1`: the row hypothesis of
`TauCeti.exists_ribet_element_of_tied_rows`. -/
theorem exists_sum_mul_eq_add_mul_of_mem_tiedRows [Fintype ι]
    (h𝒥 : IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ κ ε)
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O))) {gen : ι → G}
    {z : G → ι → O} (hz : ∀ g x, u x g - 1 = ∑ i, z g i • (u x (gen i) - 1))
    {ρ₀ : (MvPolynomial J O)[G]} {r : ι → (MvPolynomial J O)[G]}
    (hr : r ∈ MonoidAlgebra.tiedRows gen (tieIdeal U p κ τ φ ε ρ₀)) :
    ∃ a ∈ Submodule.span (MvPolynomial J O)[G] {w | ∀ g : G,
        (fun x ↦ MvPolynomial.map (algebraMap O L) (U x (w * single g 1)).trace) ∈ 𝒥},
      ∃ c ∈ Submodule.span (MvPolynomial J O)[G]
        (Set.range fun i ↦ single (gen i) (1 : MvPolynomial J O) - 1),
        ∑ i, r i * (single (gen i) 1 - 1) = a + c * ρ₀ := by
  obtain ⟨a, ha, _, ⟨m, hm, rfl⟩, hsum⟩ :=
    Submodule.mem_sup.1 (h𝒥.tieIdeal_le hU ρ₀ (MonoidAlgebra.mem_tiedRows.1 hr))
  -- `m` acts as some `m'` in the left ideal of the `gen i - 1`, and `(m - m') ρ₀` acts as `0`.
  obtain ⟨m', hm', hmm'⟩ := exists_mem_span_forall_map_eq_sub_augmentation hU hz m
  have hker : (m - m') * ρ₀ ∈ Submodule.span (MvPolynomial J O)[G] {w | ∀ g : G,
      (fun x ↦ MvPolynomial.map (algebraMap O L) (U x (w * single g 1)).trace) ∈ 𝒥} := by
    refine Submodule.subset_span fun g ↦ ?_
    have h0 : (fun x ↦ MvPolynomial.map (algebraMap O L)
        (U x ((m - m') * ρ₀ * single g 1)).trace) = 0 := by
      ext1 x
      simp [hmm' x, RingHom.mem_ker.1 hm]
    rw [h0]
    exact 𝒥.zero_mem
  refine ⟨a + (m - m') * ρ₀, add_mem ha hker, m', hm', ?_⟩
  rw [← hsum, LinearMap.mulRight_apply, sub_mul, add_assoc, sub_add_cancel]

/-- **Ribet's element for the tied rows of the block and of the characters.** Let `u x g`
(`x ∈ Y`, `g ∈ G`) be matrices over `O` with coordinates `z g` in the `u x (gen i) - 1`, extended to
`U x : R_J[G] → M_σ(R_J)`, `R_J = O[X_j]`, and let `𝒥` be a trace ideal for the `u x g` read over
`L`, for `p`, the `τ k`, `φ k`, the indices `κ k` and the `ε j`. Suppose that on a finite `𝓧 ⊆ Y`
every `U x` is, after reindexing along `e`, the block sum of `ψ x` and of characters `η t`, with
`η t₀` trivial, and that `γ x` acts on `ψ x` by a scalar `y x ∈ O` with `y x - 1` a unit and
trivially on every character. Let `q₀ ∈ R_J[G]` act as `μ₀` on `η t₀` and as `0` on the other
characters, and let `B₀` and the `M m` (`m ∈ I`) be square matrices whose rows are tied
(`TauCeti.MonoidAlgebra.tiedRows`) for the `gen i` and the tie ideal of the tied normalizer of
`(γ', a', c₁)`, and `c m ∈ R_J` weights. Then some `f ∈ S` multiplies every family
`x ↦ det (∑_g θ_g (u x g - 1))`, `θ : G →₀ O`, read over `L`, into `𝒥`, and at every `x ∈ 𝓧`
takes the value `∑ m, c m * (μ₀ * det (ψ x B₀) * ∏ t, det (η t (M m)))`, read over `L`. -/
theorem exists_ribet_element_sum_of_isTraceIdeal {r T I : Type*} [Fintype r] [DecidableEq r]
    [Fintype T] [DecidableEq T] [Fintype I] [Fintype ι] [DecidableEq ι] {e : r ⊕ T ≃ σ}
    (h𝒥 : IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ κ ε)
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O))) {gen : ι → G}
    {z : G → ι → O} (hz : ∀ g x, u x g - 1 = ∑ i, z g i • (u x (gen i) - 1)) {𝓧 : Set Y}
    [Finite 𝓧] (ψ : 𝓧 → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] Matrix r r (MvPolynomial J O))
    (η : T → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] MvPolynomial J O)
    (hu : ∀ (x : 𝓧) (v : (MvPolynomial J O)[G]),
      U x v = reindex e e (fromBlocks (ψ x v) 0 0 (diagonal fun t ↦ η t v)))
    (t₀ : T) (hη₀ : ∀ g, η t₀ (single g 1) = 1) (γ : 𝓧 → G) (y : 𝓧 → O)
    (hψγ : ∀ x, ψ x (single (γ x) 1) = y x • 1) (hy : ∀ x, IsUnit (y x - 1))
    (hηγ : ∀ x t, η t (single (γ x) 1) = 1) (γ' a' : G) (c₁ : O) {q₀ : (MvPolynomial J O)[G]}
    {μ₀ : MvPolynomial J O} (hq₀ : ∀ t, η t q₀ = if t = t₀ then μ₀ else 0)
    (B₀ : Matrix ι ι (MvPolynomial J O)[G])
    (hB₀ : ∀ i, B₀ i ∈ MonoidAlgebra.tiedRows gen
      (tieIdeal U p κ τ φ ε (tiedNormalizer γ' a' c₁)))
    (c : I → MvPolynomial J O) (M : I → Matrix ι ι (MvPolynomial J O)[G])
    (hM : ∀ m i, M m i ∈ MonoidAlgebra.tiedRows gen
      (tieIdeal U p κ τ φ ε (tiedNormalizer γ' a' c₁))) :
    ∃ f ∈ S, (∀ θ : G →₀ O, f * (fun x ↦ MvPolynomial.C
        (algebraMap O L (Finsupp.linearCombination O (fun g ↦ u x g - 1) θ).det)) ∈ 𝒥) ∧
      ∀ x : 𝓧, f x = MvPolynomial.map (algebraMap O L) (∑ m, c m * (μ₀ *
        (comp ι ι r r (MvPolynomial J O) (B₀.map (ψ x))).det * ∏ t, ((M m).map (η t)).det)) := by
  obtain ⟨k, hkψ, hkη⟩ := exists_forall_map_eq_zero_and_forall_map_eq_one ψ η γ
    (fun x ↦ algebraMap O _ (y x)) (fun x ↦ by rw [algebraMap_smul, hψγ])
    (fun x ↦ by simpa using (hy x).map (algebraMap O (MvPolynomial J O))) hηγ
  have hη₀ρ : η t₀ (tiedNormalizer γ' a' c₁) = 0 := by
    simpa [hη₀] using AlgHom.map_tiedNormalizer_of_eq_one ((η t₀).restrictScalars O) (hη₀ γ') a' c₁
  -- `S` and `𝒥` over `R_J`, which acts on `L[X_j]` through `MvPolynomial.map`. `S'` and `𝒥'` have
  -- the members of `S` and `𝒥`; `c ∈ S'` and `⟨c, c.property⟩ ∈ S` both act as `c`.
  let _ : Algebra (MvPolynomial J O) (MvPolynomial J L) := MvPolynomial.algebraMvPolynomial
  let S' : Subalgebra (MvPolynomial J O) (Y → MvPolynomial J L) :=
    { S with
      algebraMap_mem' c := by
        rw [Pi.algebraMap_def, MvPolynomial.algebraMap_def]
        exact h𝒥.map_mem c }
  let 𝒥' : Submodule S' (Y → MvPolynomial J L) :=
    { 𝒥.toAddSubmonoid with
      smul_mem' c v hv := by
        rw [Subalgebra.smul_def, ← Subalgebra.smul_def (⟨c, c.property⟩ : S)]
        exact 𝒥.smul_mem _ hv }
  have hS' (g : G) (n : ℕ) : (fun x ↦ algebraMap (MvPolynomial J O) (MvPolynomial J L)
      ((U x (single g 1)).charpoly.coeff n)) ∈ S' := by
    have hcoeff : (fun x ↦ algebraMap (MvPolynomial J O) (MvPolynomial J L)
        ((U x (single g 1)).charpoly.coeff n)) =
        fun x ↦ MvPolynomial.C (((u x g).map (algebraMap O L)).charpoly.coeff n) := by
      ext1 x
      simp [hU, Matrix.charpoly_map, MvPolynomial.algebraMap_eq]
    exact hcoeff ▸ h𝒥.C_charpoly_coeff_mem g n
  have mem_𝒥' {v : Y → MvPolynomial J L} : v ∈ 𝒥' ↔ v ∈ 𝒥 := by
    simp only [𝒥', Submodule.mem_mk, Submodule.mem_toAddSubmonoid]
  -- Tied rows give the row hypothesis of Ribet's element, whose `w` for `𝒥'` are those for `𝒥`.
  have hrow {R : Matrix ι ι (MvPolynomial J O)[G]} (hR : ∀ i, R i ∈ MonoidAlgebra.tiedRows gen
      (tieIdeal U p κ τ φ ε (tiedNormalizer γ' a' c₁))) (i : ι) :
      ∃ a ∈ Submodule.span (MvPolynomial J O)[G] {w | ∀ g : G, (fun x ↦ algebraMap
          (MvPolynomial J O) (MvPolynomial J L) (U x (w * single g 1)).trace) ∈ 𝒥'},
        ∃ c ∈ Submodule.span (MvPolynomial J O)[G]
          (Set.range fun i ↦ single (gen i) (1 : MvPolynomial J O) - 1),
          (R *ᵥ fun i ↦ single (gen i) 1 - 1) i = a + c * tiedNormalizer γ' a' c₁ := by
    simpa only [mulVec, dotProduct, MvPolynomial.algebraMap_def, mem_𝒥'] using
      exists_sum_mul_eq_add_mul_of_mem_tiedRows h𝒥 hU hz (hR i)
  obtain ⟨f, hfS, hf𝒥, hf⟩ := exists_ribet_element_sum_of_tied_rows_of_blocks U S' hS' 𝒥'
    (fun i ↦ single (gen i) 1 - 1) (tiedNormalizer γ' a' c₁) ψ η hu t₀ hη₀ρ hkψ hkη hq₀ B₀
    (hrow hB₀) c M fun m ↦ hrow (hM m)
  refine ⟨f, hfS, fun θ ↦ ?_, fun x ↦ by rw [hf x, MvPolynomial.algebraMap_def]⟩
  obtain ⟨v, hv, hUv⟩ := exists_mem_span_forall_map_eq_linearCombination hU hz θ
  have hdet : (fun x ↦ algebraMap (MvPolynomial J O) (MvPolynomial J L) (U x v).det) =
      fun x ↦ MvPolynomial.C
        (algebraMap O L (Finsupp.linearCombination O (fun g ↦ u x g - 1) θ).det) := by
    ext1 x
    rw [hUv x, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp [MvPolynomial.algebraMap_eq]
  exact hdet ▸ mem_𝒥'.1 (hf𝒥 v hv)

end FirstOrder

end TauCeti
