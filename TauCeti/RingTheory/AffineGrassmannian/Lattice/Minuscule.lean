/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Minuscule
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RelativePosition
public import TauCeti.RingTheory.Grassmannian.CoordinateSubspace
import TauCeti.Algebra.Notation.Indicator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.RingTheory.Grassmannian.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The Białynicki–Birula isomorphism for minuscule lattices

Let `B → K` be an injective map of commutative rings and let `ξ : B` be invertible in `K`, for
example `K = B[1/ξ]` for a nonzerodivisor `ξ`. A lattice `Λ` in `Kⁿ` defines the ascending
filtration `Fil^m = (Bⁿ ∩ ξ^{-m} Λ) / (ξ Bⁿ ∩ ξ^{-m} Λ)` of `(B ⧸ ξ)ⁿ`
(`Submodule.latticeFiltration`). For a general lattice the steps need not be direct summands, and
the filtration does not determine `Λ`.

This file treats the minuscule case: the lattices `Λ` with `ξ Bⁿ ⊆ Λ ⊆ Bⁿ` for which `Bⁿ ⧸ Λ` is
finite projective of rank `k` over `B ⧸ (ξ)`. For these `Fil^m` is zero for `m < 0` and everything
for `m ≥ 1`, and `Fil^0` is a direct summand with quotient of rank `k`. Sending `Λ` to `Fil^0` is a
bijection onto the points of the Grassmannian of quotients of rank `k` of `(B ⧸ ξ)ⁿ`
(`TauCeti.ProjectiveLattice.bialynickiBirulaEquiv`). It is equivariant for `GLₙ(B)`. If `K` is the
localization of `B` at a submonoid `S`, it is also compatible with base change along maps `B → B'`,
which need not be flat, to the localization `K'` of `B'` at the image of `S`, provided that
`B' → K'` is injective.

Over a local ring `B`, the lattices in question are the ones in relative
position `μ` to `Bⁿ`, for the cocharacter `μ` with `k` entries `1` and all others `0`
(`TauCeti.ProjectiveLattice.isMinusculeModification_standard_iff_hasRelativePosition`). If moreover
`K` is a localization of `B`, the same holds with any lattice in place of `Bⁿ`
(`TauCeti.ProjectiveLattice.isMinusculeModification_iff_hasRelativePosition`). So for `B = B_dR⁺(C)`
the bijection is the Białynicki–Birula isomorphism on `C`-points, from the open Schubert cell of the
minuscule cocharacter `μ` of `GLₙ` to a Grassmannian.

## Main definitions

* `TauCeti.ProjectiveLattice.bialynickiBirulaEquiv`: the lattices `ξ Bⁿ ⊆ Λ ⊆ Bⁿ` with `Bⁿ ⧸ Λ`
  finite projective of rank `k` over `B ⧸ (ξ)` are the points of a Grassmannian.

## Main results

* `TauCeti.ProjectiveLattice.toSubmodule_bialynickiBirulaEquiv`: the point attached to `Λ` is the
  step `Fil^0` of the filtration of `(B ⧸ ξ)ⁿ` defined by `Λ`.
* `TauCeti.ProjectiveLattice.IsMinusculeModification.latticeFiltration_eq_bot`,
  `TauCeti.ProjectiveLattice.IsMinusculeModification.latticeFiltration_eq_top`: the other steps.
* `TauCeti.ProjectiveLattice.toSubmodule_bialynickiBirulaEquiv_smul`: equivariance for `GLₙ(B)`.
* `TauCeti.ProjectiveLattice.toSubmodule_bialynickiBirulaEquiv_baseChange`: compatibility with base
  change of lattices, for `K` a localization of `B` and `K'` the corresponding localization of `B'`.
* `TauCeti.ProjectiveLattice.coe_bialynickiBirulaEquiv_symm_coordinateSubspacePoint`: coordinate
  subspaces correspond to diagonal lattices.
* `TauCeti.ProjectiveLattice.isMinusculeModification_standard_iff_hasRelativePosition`: over a local
  ring `B`, the minuscule modifications of `Bⁿ` are the lattices of minuscule relative position to
  `Bⁿ`.
* `TauCeti.ProjectiveLattice.isMinusculeModification_iff_hasRelativePosition`: over a local ring `B`
  of which `K` is a localization, the minuscule modifications of any lattice `Λ` are the lattices of
  minuscule relative position to `Λ`.

## References

* A. Caraiani, P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), Proposition 3.4.3.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VI.2.
-/

public section

open Finset Matrix Module
open scoped Module.Grassmannian

namespace TauCeti.ProjectiveLattice

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {n : Type*} {ξ : B}

section BialynickiBirula

variable [Finite n] (k : ℕ) (hξ : IsUnit (algebraMap B K ξ))

/-- **The Białynicki–Birula isomorphism for minuscule lattices.** Let `B → K` be injective and
`ξ : B` invertible in `K`. The lattices `Λ` with `ξ Bⁿ ⊆ Λ ⊆ Bⁿ` for which `Bⁿ ⧸ Λ` is finite
projective of rank `k` over `B ⧸ (ξ)` are the points of the Grassmannian of quotients of rank `k` of
`(B ⧸ ξ)ⁿ`. The lattice `Λ` goes to the reduction `Λ ⧸ ξ Bⁿ`, which is the step `Fil^0` of the
filtration defined by `Λ` (`toSubmodule_bialynickiBirulaEquiv`). -/
noncomputable def bialynickiBirulaEquiv :
    {Λ : ProjectiveLattice B K (n → K) // IsMinusculeModification ξ k (standard B K n) Λ} ≃
      G(k, n → B ⧸ Ideal.span {ξ}; B ⧸ Ideal.span {ξ}) :=
  (minusculeModificationEquiv k (mem_nonZeroDivisors_of_injective
    (FaithfulSMul.algebraMap_injective B K) hξ.mem_nonZeroDivisors) hξ _).trans
      (standardQuotientEquiv K (Ideal.span {ξ}) n).grassmannianCongr

variable {k}

/-- The reduction modulo `ξ` of a vector `x` of `Bⁿ` lies in the point attached to `Λ` exactly when
`x` lies in `Λ`. -/
@[simp]
theorem mk_mem_bialynickiBirulaEquiv_iff
    {Λ : {Λ : ProjectiveLattice B K (n → K) // IsMinusculeModification ξ k (standard B K n) Λ}}
    {x : n → B} :
    (fun i ↦ Ideal.Quotient.mk (Ideal.span {ξ}) (x i)) ∈
        (bialynickiBirulaEquiv k hξ Λ).toSubmodule ↔ (fun i ↦ algebraMap B K (x i)) ∈ Λ.val := by
  rw [bialynickiBirulaEquiv, Equiv.trans_apply, LinearEquiv.toSubmodule_grassmannianCongr_apply,
    ← standardQuotientEquiv_mk_standardEquiv K, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply, minusculeModificationEquiv_apply,
    IsMinusculeModification.mk_mem_toGrassmannian_iff, coe_standardEquiv_apply]

/-- The point of the Grassmannian attached to `Λ` is the step `Fil^0` of the filtration of
`(B ⧸ ξ)ⁿ` defined by `Λ`. -/
theorem toSubmodule_bialynickiBirulaEquiv
    (Λ : {Λ : ProjectiveLattice B K (n → K) // IsMinusculeModification ξ k (standard B K n) Λ}) :
    (bialynickiBirulaEquiv k hξ Λ).toSubmodule = Λ.val.toSubmodule.latticeFiltration hξ 0 := by
  ext y
  simp only [Submodule.mem_latticeFiltration, zpow_zero, one_smul, mem_toSubmodule]
  constructor
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left y
    exact fun h ↦ ⟨x, (mk_mem_bialynickiBirulaEquiv_iff hξ).1 h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mk_mem_bialynickiBirulaEquiv_iff hξ).2 hx

/-- A vector `x` of `Bⁿ` lies in the lattice attached to a point `N` of the Grassmannian exactly
when its reduction modulo `ξ` lies in `N`. -/
@[simp]
theorem algebraMap_mem_bialynickiBirulaEquiv_symm_iff
    {N : G(k, n → B ⧸ Ideal.span {ξ}; B ⧸ Ideal.span {ξ})} {x : n → B} :
    (fun i ↦ algebraMap B K (x i)) ∈ ((bialynickiBirulaEquiv (K := K) k hξ).symm N).val ↔
      (fun i ↦ Ideal.Quotient.mk (Ideal.span {ξ}) (x i)) ∈ N.toSubmodule := by
  rw [← mk_mem_bialynickiBirulaEquiv_iff hξ, Equiv.apply_symm_apply]

/-- The lattice attached to a point `N` of the Grassmannian consists of the vectors of `Bⁿ` whose
reduction modulo `ξ` lies in `N`. -/
theorem mem_bialynickiBirulaEquiv_symm_iff {N : G(k, n → B ⧸ Ideal.span {ξ}; B ⧸ Ideal.span {ξ})}
    {v : n → K} : v ∈ ((bialynickiBirulaEquiv (K := K) k hξ).symm N).val ↔
      ∃ x : n → B, (fun i ↦ algebraMap B K (x i)) = v ∧
        (fun i ↦ Ideal.Quotient.mk (Ideal.span {ξ}) (x i)) ∈ N.toSubmodule := by
  obtain ⟨Λ, rfl⟩ := (bialynickiBirulaEquiv (K := K) k hξ).surjective N
  simp only [Equiv.symm_apply_apply, mk_mem_bialynickiBirulaEquiv_iff]
  refine ⟨fun hv ↦ ?_, by rintro ⟨x, rfl, hx⟩; exact hx⟩
  choose x hx using mem_standard.1 (Λ.property.le hv)
  obtain rfl : (fun i ↦ algebraMap B K (x i)) = v := funext hx
  exact ⟨x, rfl, hv⟩

/-- The filtration defined by a minuscule lattice `Λ ⊆ Bⁿ` is zero in negative degrees. -/
theorem IsMinusculeModification.latticeFiltration_eq_bot {Λ : ProjectiveLattice B K (n → K)}
    (h : IsMinusculeModification ξ k (standard B K n) Λ) {m : ℤ} (hm : m < 0) :
    Λ.toSubmodule.latticeFiltration hξ m = ⊥ :=
  Submodule.latticeFiltration_eq_bot (FaithfulSMul.algebraMap_injective B K) (a := 0) (by
    cases nonempty_fintype n
    classical
    rw [← toSubmodule_diagonal, toSubmodule_le_toSubmodule]
    exact h.le.trans (diagonal_zero hξ).ge) hm

/-- The filtration defined by a minuscule lattice `Λ ⊇ ξ Bⁿ` is everything in positive degrees. -/
theorem IsMinusculeModification.latticeFiltration_eq_top {Λ : ProjectiveLattice B K (n → K)}
    (h : IsMinusculeModification ξ k (standard B K n) Λ) {m : ℤ} (hm : 1 ≤ m) :
    Λ.toSubmodule.latticeFiltration hξ m = ⊤ :=
  Submodule.latticeFiltration_eq_top (a := 1) (by
    cases nonempty_fintype n
    classical
    rw [← toSubmodule_diagonal, toSubmodule_le_toSubmodule]
    exact mod_cast (diagonal_const_natCast_le_iff 1 hξ).2 (by simpa using h.smul_mem)) hm

end BialynickiBirula

section Equivariance

variable [Fintype n] [DecidableEq n] {k : ℕ} {Λ : ProjectiveLattice B K (n → K)}

/-- Translation by `g ∈ GLₙ(B)` preserves and reflects minuscule modifications of `Bⁿ`. -/
@[simp]
theorem isMinusculeModification_standard_map_smul_iff (g : GL n B) :
    IsMinusculeModification ξ k (standard B K n) (GeneralLinearGroup.map (algebraMap B K) g • Λ) ↔
      IsMinusculeModification ξ k (standard B K n) Λ := by
  conv_lhs => rw [← map_smul_standard g]
  exact isMinusculeModification_GL_smul_iff _

/-- **Equivariance.** For `g ∈ GLₙ(B)`, the point attached to `g Λ` is the image under `g mod ξ` of
the point attached to `Λ`. -/
theorem toSubmodule_bialynickiBirulaEquiv_smul (hξ : IsUnit (algebraMap B K ξ)) (g : GL n B)
    (h : IsMinusculeModification ξ k (standard B K n) Λ) :
    (bialynickiBirulaEquiv k hξ ⟨GeneralLinearGroup.map (algebraMap B K) g • Λ,
      (isMinusculeModification_standard_map_smul_iff g).2 h⟩).toSubmodule =
      (bialynickiBirulaEquiv k hξ ⟨Λ, h⟩).toSubmodule.map
        ((g : Matrix n n B).map (Ideal.Quotient.mk (Ideal.span {ξ}))).mulVecLin := by
  rw [toSubmodule_bialynickiBirulaEquiv, toSubmodule_bialynickiBirulaEquiv, toSubmodule_GL_smul,
    GeneralLinearGroup.val_map_apply, Submodule.latticeFiltration_map_mulVecLin]

end Equivariance

section BaseChange

variable [Finite n] {k : ℕ} {B' K' : Type*} [CommRing B'] [CommRing K'] [Algebra B' K']
  [Algebra B B'] [Algebra K K'] [Algebra B K'] [IsScalarTower B K K'] [IsScalarTower B B' K']
  (S : Submonoid B) [IsLocalization S K] [IsLocalization (Algebra.algebraMapSubmonoid B' S) K']
  [FaithfulSMul B' K']

/-- The base change along `B → B'` of a minuscule modification of `Bⁿ` is a minuscule modification
of `B'ⁿ`, for `K` a localization of `B` and `K'` the corresponding localization of `B'`. -/
theorem IsMinusculeModification.baseChange_standard {Λ : ProjectiveLattice B K (n → K)}
    (h : IsMinusculeModification ξ k (standard B K n) Λ) :
    IsMinusculeModification (algebraMap B B' ξ) k (standard B' K' n)
      (Λ.baseChange B' S (.finitePow n (.linearMap K K'))) := by
  rw [← ProjectiveLattice.baseChange_standard (K := K) S n]
  exact h.baseChange S _

omit [FaithfulSMul B K] [Algebra B B'] in
/-- The base change along a ring map `f : B → B'` of a minuscule modification of `Bⁿ ⊆ B[1/m]ⁿ` is
a minuscule modification of `B'ⁿ ⊆ B'[1/m]ⁿ`, for a natural number `m`. -/
theorem IsMinusculeModification.awayNatCastBaseChange_standard {m : ℕ}
    [FaithfulSMul B (Localization.Away (m : B))] [FaithfulSMul B' (Localization.Away (m : B'))]
    {Λ : ProjectiveLattice B (Localization.Away (m : B)) (n → Localization.Away (m : B))}
    (h : IsMinusculeModification ξ k (standard B (Localization.Away (m : B)) n) Λ) (f : B →+* B') :
    IsMinusculeModification (f ξ) k (standard B' (Localization.Away (m : B')) n)
      (Λ.awayNatCastBaseChange f) := by
  simpa only [ProjectiveLattice.awayNatCastBaseChange_standard] using h.awayNatCastBaseChange f

/-- **Base change.** Let `B → B'` be a map of commutative rings, `K` the localization of `B` at `S`
and `K'` the localization of `B'` at the image of `S`, with `B' → K'` injective. The point attached
to the base change of `Λ` is the span over `B' ⧸ (ξ)` of the image of the point attached to `Λ`. The
map `B → B'` need not be flat. -/
theorem toSubmodule_bialynickiBirulaEquiv_baseChange (hξ : IsUnit (algebraMap B K ξ))
    {Λ : ProjectiveLattice B K (n → K)} (h : IsMinusculeModification ξ k (standard B K n) Λ) :
    (bialynickiBirulaEquiv k (by
        rw [← IsScalarTower.algebraMap_apply B B' K', IsScalarTower.algebraMap_apply B K K']
        exact hξ.map (algebraMap K K'))
      ⟨_, h.baseChange_standard (B' := B') (K' := K') S⟩).toSubmodule =
      Submodule.span (B' ⧸ Ideal.span {algebraMap B B' ξ})
        ((fun (y : n → B ⧸ Ideal.span {ξ}) i ↦ Ideal.quotientMap (Ideal.span {algebraMap B B' ξ})
            (algebraMap B B') (Ideal.span_singleton_le_iff_mem _ |>.2
              (Ideal.mem_span_singleton_self _)) (y i)) ''
          (bialynickiBirulaEquiv k hξ ⟨Λ, h⟩).toSubmodule) := by
  let : Algebra (B ⧸ Ideal.span {ξ}) (B' ⧸ Ideal.span {algebraMap B B' ξ}) :=
    Ideal.Quotient.algebraQuotientOfLEComap
      ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _))
  let φ := (Algebra.linearMap (B ⧸ Ideal.span {ξ}) (B' ⧸ Ideal.span {algebraMap B B' ξ})).compLeft n
  -- The `algebraMap` of this algebra is `Ideal.quotientMap`, by definition.
  have hφ : ⇑φ = fun y i ↦ Ideal.quotientMap _ (algebraMap B B')
      ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _)) (y i) := rfl
  rw [← hφ]
  -- Both points have quotients of rank `k`, so it suffices to compare the generators.
  refine Grassmannian.toSubmodule_eq_span_of_span_le
    (IsBaseChange.finitePow n (.linearMap _ _)).liftBaseChange_bijective.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left y
  have hx := apply_mem_baseChange (B' := B') S (.finitePow n (.linearMap K K'))
    ((mk_mem_bialynickiBirulaEquiv_iff hξ).1 hy)
  have hxφ : φ (Ideal.Quotient.mk _ ∘ x) = fun i ↦ Ideal.Quotient.mk _ (algebraMap B B' (x i)) := by
    simp only [hφ, Function.comp_apply, Ideal.quotientMap_mk]
  rw [SetLike.mem_coe, hxφ, mk_mem_bialynickiBirulaEquiv_iff]
  convert hx using 1
  ext i
  simp [← IsScalarTower.algebraMap_apply]

end BaseChange

section RelativePosition

variable [Fintype n] [DecidableEq n] {Λ Λ' : ProjectiveLattice B K (n → K)} {μ : n → ℕ}
  {hξ : IsUnit (algebraMap B K ξ)}

/-- **Coordinate subspaces and diagonal lattices.** The coordinate subspace of `(B ⧸ ξ)ⁿ` spanned by
the `eᵢ` with `i ∈ S` corresponds to the diagonal lattice with entry `1` for `i ∈ S` and `ξ` for
`i ∉ S`. -/
@[simp]
theorem coe_bialynickiBirulaEquiv_symm_coordinateSubspacePoint
    (hξ : IsUnit (algebraMap B K ξ)) (S : Finset n) :
    ((bialynickiBirulaEquiv (K := K) _ hξ).symm
      (Grassmannian.coordinateSubspacePoint (B ⧸ Ideal.span {ξ}) S)).val =
        diagonal (fun i ↦ ((if i ∈ S then 0 else 1 : ℕ) : ℤ)) hξ := by
  have key (x : n → B) : (fun i ↦ Ideal.Quotient.mk (Ideal.span {ξ}) (x i)) ∈
      (Grassmannian.coordinateSubspacePoint (B ⧸ Ideal.span {ξ}) S).toSubmodule ↔
        (fun i ↦ algebraMap B K (x i)) ∈
          diagonal (fun i ↦ ((if i ∈ S then 0 else 1 : ℕ) : ℤ)) hξ := by
    rw [Grassmannian.mem_coordinateSubspacePoint_iff, ← coe_standardEquiv_apply,
      coe_standardEquiv_mem_diagonal_natCast_iff]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ S <;>
      simp [hi, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  ext v
  rw [mem_bialynickiBirulaEquiv_symm_iff]
  refine ⟨by rintro ⟨x, rfl, hx⟩; exact (key x).1 hx, fun hv ↦ ?_⟩
  choose x hx using mem_standard.1 (diagonal_natCast_le_standard _ hξ hv)
  obtain rfl : (fun i ↦ algebraMap B K (x i)) = v := funext hx
  exact ⟨x, rfl, (key x).2 hv⟩

/-- If all entries of `μ` are `0` or `1`, the diagonal lattice of type `μ` corresponds to a
coordinate subspace. -/
private theorem exists_symm_coordinateSubspacePoint_eq_diagonal
    (hξ : IsUnit (algebraMap B K ξ)) (hμ : ∀ i, μ i ≤ 1) :
    ∃ S : Finset n, #Sᶜ = #{i | 0 < μ i} ∧ ((bialynickiBirulaEquiv (K := K) _ hξ).symm
      (Grassmannian.coordinateSubspacePoint (B ⧸ Ideal.span {ξ}) S)).val =
        diagonal (fun i ↦ (μ i : ℤ)) hξ := by
  obtain ⟨T, rfl⟩ := Set.exists_finset_eq_indicator_one
    fun i ↦ Nat.le_one_iff_eq_zero_or_eq_one.1 (hμ i)
  refine ⟨Tᶜ, by simp [Set.indicator_apply, apply_ite (0 < ·)], ?_⟩
  rw [coe_bialynickiBirulaEquiv_symm_coordinateSubspacePoint]
  simp [Set.indicator_apply]

/-- If all entries of `μ` are `0` or `1`, a lattice `Λ'` in relative position `μ` to `Λ` is a
minuscule modification of `Λ`, of rank the number of entries equal to `1`. -/
theorem HasRelativePosition.isMinusculeModification
    (h : HasRelativePosition hξ (fun i ↦ (μ i : ℤ)) Λ Λ') (hμ : ∀ i, μ i ≤ 1) :
    IsMinusculeModification ξ #{i | 0 < μ i} Λ Λ' := by
  obtain ⟨g, rfl, rfl⟩ := hasRelativePosition_iff.1 h
  obtain ⟨S, hS, hSμ⟩ := exists_symm_coordinateSubspacePoint_eq_diagonal hξ hμ
  rw [isMinusculeModification_GL_smul_iff, ← hS, ← hSμ]
  exact Subtype.property _

/-- **Minuscule modifications of the standard lattice and relative position.** Let `B` be a local
ring and `B → K` injective. If all entries of `μ` are `0` or `1`, the minuscule modifications of
`Bⁿ` of rank the number of entries equal to `1` are the lattices in relative position `μ` to
`Bⁿ`. -/
theorem isMinusculeModification_standard_iff_hasRelativePosition [IsLocalRing B]
    (hμ : ∀ i, μ i ≤ 1) :
    IsMinusculeModification ξ #{i | 0 < μ i} (standard B K n) Λ ↔
      HasRelativePosition hξ (fun i ↦ (μ i : ℤ)) (standard B K n) Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isMinusculeModification hμ⟩
  rw [hasRelativePosition_standard_iff]
  obtain ⟨S, hS, hSμ⟩ := exists_symm_coordinateSubspacePoint_eq_diagonal hξ hμ
  rw [← hS] at h
  -- The point of the Grassmannian attached to `Λ` is a translate of a coordinate subspace by an
  -- element of `GL n (B ⧸ ξ)`, which lifts to `GL n B`.
  obtain ⟨u, hu⟩ : ∃ u : GL n B, (Grassmannian.coordinateSubspacePoint (B ⧸ Ideal.span {ξ})
      S).toSubmodule.map ((u : Matrix n n B).map (Ideal.Quotient.mk (Ideal.span {ξ}))).mulVecLin =
        (bialynickiBirulaEquiv _ hξ ⟨Λ, h⟩).toSubmodule := by
    cases subsingleton_or_nontrivial (B ⧸ Ideal.span {ξ})
    · exact ⟨1, Subsingleton.elim _ _⟩
    have : IsLocalRing (B ⧸ Ideal.span {ξ}) :=
      .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {ξ})) :=
      .of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨u, hu⟩ := Grassmannian.exists_GL_map_coordinateSubspacePoint_eq S
      (bialynickiBirulaEquiv _ hξ ⟨Λ, h⟩)
    obtain ⟨u, rfl⟩ := GeneralLinearGroup.map_surjective (Ideal.Quotient.mk (Ideal.span {ξ}))
      Ideal.Quotient.mk_surjective u
    rw [GeneralLinearGroup.val_map_apply] at hu
    exact ⟨u, hu⟩
  refine ⟨u, ?_⟩
  set D := (bialynickiBirulaEquiv (K := K) _ hξ).symm
    (Grassmannian.coordinateSubspacePoint (B ⧸ Ideal.span {ξ}) S) with hD
  have h' := toSubmodule_bialynickiBirulaEquiv_smul hξ u D.property
  rw [Subtype.coe_eta, hD, Equiv.apply_symm_apply] at h'
  have := (bialynickiBirulaEquiv (K := K) _ hξ).injective
    (Grassmannian.ext (h'.trans hu))
  rw [← hSμ]
  exact congrArg Subtype.val this

/-- **Minuscule modifications and relative position.** Let `B` be a local ring and `K` a
localization of `B`. If all entries of `μ` are `0` or `1`, the minuscule modifications of `Λ` of
rank the number of entries equal to `1` are the lattices in relative position `μ` to `Λ`. -/
theorem isMinusculeModification_iff_hasRelativePosition [IsLocalRing B] (T : Submonoid B)
    [IsLocalization T K] (hμ : ∀ i, μ i ≤ 1) :
    IsMinusculeModification ξ #{i | 0 < μ i} Λ Λ' ↔
      HasRelativePosition hξ (fun i ↦ (μ i : ℤ)) Λ Λ' := by
  -- Reduce to `Λ = Bⁿ`, since `GL n K` acts transitively on the lattices.
  obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq T Λ
  obtain ⟨Λ', rfl⟩ := MulAction.surjective g Λ'
  rw [isMinusculeModification_GL_smul_iff, hasRelativePosition_smul_iff,
    isMinusculeModification_standard_iff_hasRelativePosition hμ]

end RelativePosition

end TauCeti.ProjectiveLattice
