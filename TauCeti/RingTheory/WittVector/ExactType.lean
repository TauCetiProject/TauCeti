/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.RingTheory.Filtration.Demazure
import TauCeti.RingTheory.Filtration.Demazure.BaseChange
import TauCeti.RingTheory.Filtration.Demazure.ExactType
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.TensorProduct
import TauCeti.RingTheory.WittVector.Units

/-!
# Witt modules of constant type

Let `R` be a perfect ring of characteristic `p` and `Q` a finite module over the Witt vectors
`W(R)`, for instance the cokernel `W(R)ⁿ ⧸ Λ` of a lattice `Λ ⊆ W(R)ⁿ` of the Witt vector affine
Grassmannian. At a ring map `R → K` to a perfect field, `Q` has *type* `μ` if
`W(K) ⊗ Q ≃ ∏ j, W(K) ⧸ p ^ μ j`. This file shows that if `Q` has type `μ` at every point of
`Spec R`, then the `p`-adic filtration of `Q` behaves in the family over `R` as it does at a point:
each `p ^ i Q ⧸ p ^ (i + 1) Q` is a finite projective `R`-module of constant rank `#{j | i < μ j}`,
and `p ^ i Q = 0` once `i` bounds every part of `μ`.

The conclusion says that the `p`-adic filtration of `Q` is a Demazure filtration of type `μ`
(`Ideal.DemazureFiltration`), and in this form it is equivalent to the condition at the points
(`TauCeti.WittVector.exists_forall_N_eq_pow_smul_top_iff_forall_nonempty_linearEquiv`). The points
may be any family of perfect fields under which every prime of `R` is a kernel, so the condition
does not depend on the choice of a perfect field at each prime. More generally, exact type is local
for families of reduced `R`-algebras that are jointly surjective on spectra
(`TauCeti.WittVector.exists_forall_N_eq_pow_smul_top_iff_forall_baseChange`). These statements are
special cases of `Ideal.DemazureFiltration.exists_forall_N_eq_pow_smul_top_iff_forall_baseChange`.

The graded pieces of such a filtration are finite projective over `W(R) ⧸ p`, which is `R` through
the zeroth Witt coefficient (`WittVector.quotientPEquiv`). In terms of `R`-modules this is
`Ideal.DemazureFiltration.finite_projective_rankAtStalk_gradedPiece`, for `R` as an algebra over
`W(R)`.

A module of constant type `μ` has exactly one Demazure filtration of type `μ`, also after base
change to any reduced ring `S`
(`TauCeti.WittVector.nonempty_unique_demazureFiltration_baseChange`). For `Q = W(R)ⁿ ⧸ Λ`, this is
the statement on points that the Demazure resolution of the locus of type `≤ μ` in the Witt vector
affine Grassmannian is an isomorphism over the locus of exact type `μ`; the resolution is
constructed in `TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution`. Over any
ring `R`, perfect or not, a Demazure filtration of type `μ` of a module of type `μ` at every point
is the `p`-adic one (`TauCeti.WittVector.N_eq_pow_smul_top_of_forall_baseChange`).

Perfectness of `R` cannot be dropped in the first result. Let `R` be a field of characteristic `p`
that is not perfect, `K` its perfect closure, and `Q = R` as a `W(R)`-module. Then
`W(K) ⊗ Q ≃ W(K) ⧸ p`, but `Q` is not projective over `W(R) ⧸ p`, which is larger than `R`.

## Main results

* `TauCeti.WittVector.exists_forall_N_eq_pow_smul_top_iff_forall_baseChange`: exact type can be
  checked after base change to a jointly surjective family of reduced `R`-algebras.
* `TauCeti.WittVector.exists_forall_N_eq_pow_smul_top_iff_forall_nonempty_linearEquiv`: the `p`-adic
  filtration of `Q` is a Demazure filtration of type `μ` exactly when `Q` has type `μ` at every
  point.
* `TauCeti.WittVector.exists_forall_N_eq_pow_smul_top_baseChange`: exact type is preserved by base
  change.
* `TauCeti.WittVector.nonempty_unique_demazureFiltration_baseChange`: a module of exact type `μ` has
  a unique Demazure filtration of type `μ` after any such base change.
* `TauCeti.WittVector.N_eq_pow_smul_top_of_forall_baseChange`: a Demazure filtration of type `μ` is
  the `p`-adic one if `Q` has exact type `μ` over a jointly surjective family of `R`-algebras.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §7 (7.1–7.13).
-/

public section

open Function IsLocalRing Module

open scoped TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

/-- Every algebra map `W(R) → W(S)` sends the ideal `(p)` to `(p)`. -/
private theorem map_span_p {S : Type*} [CommRing S] [Algebra (𝕎 R) (𝕎 S)] :
    (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) (𝕎 S)) = Ideal.span {(p : 𝕎 S)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- A prime of `W(R)` containing `p` contains `V x` for every `x`, since `(V x) ^ 2 = p V (x ^ 2)`.
So it is the preimage of a prime of `R`, and if the family `φ x : R → S x` is jointly surjective on
spectra, then it is the preimage of a prime of some `W(S x)`. -/
private theorem zeroLocus_p_subset_iUnion_range_comap {X : Type*} {S : X → Type*}
    [∀ x, CommRing (S x)] [∀ x, Algebra (𝕎 R) (𝕎 (S x))]
    (φ : ∀ x, R →+* S x) (halg : ∀ x, algebraMap (𝕎 R) (𝕎 (S x)) = map (φ x))
    (hφ : ⋃ x, Set.range (PrimeSpectrum.comap (φ x)) = Set.univ) :
    PrimeSpectrum.zeroLocus (Ideal.span {(p : 𝕎 R)} : Set (𝕎 R)) ⊆
      ⋃ x, Set.range (PrimeSpectrum.comap (algebraMap (𝕎 R) (𝕎 (S x)))) := by
  intro P hP
  obtain ⟨q, rfl⟩ : P ∈ Set.range (PrimeSpectrum.comap (constantCoeff (p := p) (R := R))) := by
    rw [range_comap_of_surjective _ _ (constantCoeff_surjective p)]
    intro x hx
    have hx' : x = verschiebung (x.shift 1) := eq_iterate_verschiebung (n := 1) (by simpa using hx)
    refine P.isPrime.mem_of_pow_mem 2 ?_
    rw [hx', pow_two, ← verschiebung_mul_frobenius, frobenius_verschiebung, ← mul_assoc,
      ← nsmul_eq_mul', map_nsmul, nsmul_eq_mul]
    exact P.asIdeal.mul_mem_right _ (hP (Ideal.mem_span_singleton_self _))
  obtain ⟨x, q', rfl⟩ := Set.mem_iUnion.1 (hφ.symm ▸ Set.mem_univ q)
  refine Set.mem_iUnion.2 ⟨x, q'.comap constantCoeff, ?_⟩
  have hcomp : (constantCoeff (p := p)).comp (map (φ x)) = (φ x).comp constantCoeff :=
    RingHom.ext fun a ↦ by simp only [RingHom.comp_apply, constantCoeff_apply, map_coeff]
  rw [halg, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hcomp]

variable {Q : Type*} [AddCommGroup Q] [Module (WittVector p R) Q] {ι : Type*} [Fintype ι]
  {μ : ι → ℕ}

section BaseChange

variable (h : ∃ F : (Ideal.span {(p : WittVector p R)}).DemazureFiltration μ Q,
    ∀ i, F.N i = Ideal.span {(p : WittVector p R)} ^ i • ⊤)
  (S : Type*) [CommRing S] [IsReduced S] [Algebra (WittVector p R) (WittVector p S)]
include h

/-- **Exact type is preserved by base change.** If the `p`-adic filtration of the `W(R)`-module `Q`
is a Demazure filtration of type `μ`, then so is that of `W(S) ⊗ Q`, for every reduced ring `S` and
every algebra structure of `W(S)` over `W(R)`. -/
theorem exists_forall_N_eq_pow_smul_top_baseChange :
    ∃ F : (Ideal.span {(p : 𝕎 S)}).DemazureFiltration μ (𝕎 S ⊗[𝕎 R] Q),
      ∀ i, F.N i = Ideal.span {(p : 𝕎 S)} ^ i • ⊤ := by
  obtain ⟨F, hF⟩ := h
  rw [← map_span_p (R := R)]
  exact ⟨_, F.baseChange_N_eq_pow_smul_top lTensor_subtype_span_p_injective_of_isReduced hF⟩

/-- **Uniqueness over the exact type.** If the `p`-adic filtration of the `W(R)`-module `Q` is a
Demazure filtration of type `μ`, then for every reduced ring `S` and every algebra structure of
`W(S)` over `W(R)`, the module `W(S) ⊗ Q` carries exactly one Demazure filtration of type `μ`. -/
theorem nonempty_unique_demazureFiltration_baseChange :
    Nonempty (Unique ((Ideal.span {(p : 𝕎 S)}).DemazureFiltration μ (𝕎 S ⊗[𝕎 R] Q))) := by
  obtain ⟨F, hF⟩ := exists_forall_N_eq_pow_smul_top_baseChange h S
  exact ⟨F.uniqueOfForallNEqPowSmulTop hF⟩

end BaseChange

/-- **The filtration of a module of constant type.** Let `F` be a Demazure filtration of type `μ` of
the `W(R)`-module `Q` and `φ x : R → S x` a family of ring maps that is jointly surjective on
spectra. If the `p`-adic filtration of `W(S x) ⊗ Q` is a Demazure filtration of type `μ` for every
`x`, then `F` is the `p`-adic filtration. In contrast to
`TauCeti.WittVector.exists_forall_N_eq_pow_smul_top_iff_forall_baseChange`, the ring `R` need not be
perfect, but the existence of `F` is an assumption. -/
theorem N_eq_pow_smul_top_of_forall_baseChange
    (F : (Ideal.span {(p : 𝕎 R)}).DemazureFiltration μ Q) {X : Type*} {S : X → Type*}
    [∀ x, CommRing (S x)] [∀ x, Algebra (𝕎 R) (𝕎 (S x))] (φ : ∀ x, R →+* S x)
    (halg : ∀ x, algebraMap (𝕎 R) (𝕎 (S x)) = map (φ x))
    (hφ : ⋃ x, Set.range (PrimeSpectrum.comap (φ x)) = Set.univ)
    (h : ∀ x, ∃ F' : (Ideal.span {(p : 𝕎 (S x))}).DemazureFiltration μ (𝕎 (S x) ⊗[𝕎 R] Q),
      ∀ i, F'.N i = Ideal.span {(p : 𝕎 (S x))} ^ i • ⊤) (i : ℕ) :
    F.N i = Ideal.span {(p : 𝕎 R)} ^ i • ⊤ := by
  -- Replace `S x` by its reduction `T x`, which has the same spectrum.
  let T (x : X) := S x ⧸ nilradical (S x)
  have (x : X) : IsReduced (T x) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  let π (x : X) : S x →+* T x := Ideal.Quotient.mk _
  let (x : X) : Algebra (𝕎 (S x)) (𝕎 (T x)) := (map (π x)).toAlgebra
  let (x : X) : Algebra (𝕎 R) (𝕎 (T x)) := (map ((π x).comp (φ x))).toAlgebra
  have (x : X) : IsScalarTower (𝕎 R) (𝕎 (S x)) (𝕎 (T x)) := .of_algebraMap_eq' <| by
    rw [halg, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, map_comp]
  have hT : ⋃ x, Set.range (PrimeSpectrum.comap ((π x).comp (φ x))) = Set.univ := by
    have hπ (x : X) : Set.range (PrimeSpectrum.comap (π x)) = Set.univ := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        PrimeSpectrum.zeroLocus_nilradical]
    simpa only [PrimeSpectrum.comap_comp, Set.range_comp, hπ, Set.image_univ] using hφ
  refine F.N_eq_pow_smul_top_of_forall_baseChange (fun x ↦ 𝕎 (T x))
    (fun _ ↦ lTensor_subtype_span_p_injective_of_isReduced)
    (zeroLocus_p_subset_iUnion_range_comap _ (fun _ ↦ rfl) hT) fun x ↦ ?_
  -- Over `T x` the base change of `F` and the `p`-adic filtration have the same type.
  obtain ⟨G, hG⟩ := exists_forall_N_eq_pow_smul_top_baseChange (h x) (T x)
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝕎 R) (𝕎 (S x)) (𝕎 (T x)) (𝕎 (T x)) Q
  have hG' (i : ℕ) : (Ideal.DemazureFiltration.congr (map_span_p (R := R)).symm e G).N i =
      (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) (𝕎 (T x))) ^ i • ⊤ := by
    rw [Ideal.DemazureFiltration.congr_N, hG, Submodule.map_smul'', Submodule.map_top,
      LinearEquiv.range, map_span_p]
  rw [← F.baseChange_N lTensor_subtype_span_p_injective_of_isReduced,
    (F.baseChange _ _).eq_of_forall_N_eq_pow_smul_top _ hG', hG']

variable [CharP R p] [PerfectRing R p] [Module.Finite (WittVector p R) Q]

/-- **Exact type is local on `Spec R`.** Let `R` be a perfect ring of characteristic `p`, `Q` a
finite `W(R)`-module and `φ x : R → S x` a family of ring maps to reduced rings that is jointly
surjective on spectra. The `p`-adic filtration of `Q` is a Demazure filtration of type `μ` exactly
when that of `W(S x) ⊗ Q` is one for every `x`. -/
theorem exists_forall_N_eq_pow_smul_top_iff_forall_baseChange {X : Type*} {S : X → Type*}
    [∀ x, CommRing (S x)] [∀ x, IsReduced (S x)] [∀ x, Algebra (𝕎 R) (𝕎 (S x))]
    (φ : ∀ x, R →+* S x) (halg : ∀ x, algebraMap (𝕎 R) (𝕎 (S x)) = map (φ x))
    (hφ : ⋃ x, Set.range (PrimeSpectrum.comap (φ x)) = Set.univ) :
    (∃ F : (Ideal.span {(p : 𝕎 R)}).DemazureFiltration μ Q,
        ∀ i, F.N i = Ideal.span {(p : 𝕎 R)} ^ i • ⊤) ↔
      ∀ x, ∃ F : (Ideal.span {(p : 𝕎 (S x))}).DemazureFiltration μ (𝕎 (S x) ⊗[𝕎 R] Q),
        ∀ i, F.N i = Ideal.span {(p : 𝕎 (S x))} ^ i • ⊤ := by
  have : IsReduced R := TauCeti.isReduced_of_perfectRing R p
  have : IsReduced (𝕎 R ⧸ Ideal.span {(p : 𝕎 R)}) :=
    isReduced_of_injective quotientPEquiv quotientPEquiv.injective
  rw [Ideal.DemazureFiltration.exists_forall_N_eq_pow_smul_top_iff_forall_baseChange
    ⟨{(p : 𝕎 R)}, by simp⟩ ((Ideal.span_singleton_le_iff_mem _).2 p_mem_jacobson)
    (fun x ↦ 𝕎 (S x)) (fun _ ↦ lTensor_subtype_span_p_injective_of_isReduced) ?_]
  · exact forall_congr' fun x ↦ by rw [map_span_p]
  · exact zeroLocus_p_subset_iUnion_range_comap φ halg hφ

/-- **Modules of constant type.** Let `R` be a perfect ring of characteristic `p`, `Q` a finite
`W(R)`-module, and `φ x : R → K x` ring maps to perfect fields such that every prime of `R` is the
kernel of some `φ x`, for instance the residue fields of `R`. The `p`-adic filtration of `Q` is a
Demazure filtration of type `μ` exactly when `W(K x) ⊗ Q ≃ ∏ j, W(K x) ⧸ p ^ μ j` for every `x`.

So if `Q` has type `μ` at every point of `Spec R`, then `p ^ i Q = 0` once `i` bounds every part of
`μ`, and the modules `p ^ i Q ⧸ p ^ (i + 1) Q` are finite projective over `R` of rank
`#{j | i < μ j}` (`Ideal.DemazureFiltration.finite_projective_rankAtStalk_gradedPiece`). -/
theorem exists_forall_N_eq_pow_smul_top_iff_forall_nonempty_linearEquiv {X : Type*} {K : X → Type*}
    [∀ x, Field (K x)] [∀ x, CharP (K x) p] [∀ x, PerfectRing (K x) p]
    [∀ x, Algebra (𝕎 R) (𝕎 (K x))] (φ : ∀ x, R →+* K x)
    (halg : ∀ x, algebraMap (𝕎 R) (𝕎 (K x)) = map (φ x))
    (hφ : ∀ q : PrimeSpectrum R, ∃ x, RingHom.ker (φ x) = q.asIdeal) :
    (∃ F : (Ideal.span {(p : 𝕎 R)}).DemazureFiltration μ Q,
        ∀ i, F.N i = Ideal.span {(p : 𝕎 R)} ^ i • ⊤) ↔
      ∀ x, Nonempty (𝕎 (K x) ⊗[𝕎 R] Q ≃ₗ[𝕎 (K x)] ∀ j, 𝕎 (K x) ⧸ maximalIdeal (𝕎 (K x)) ^ μ j) := by
  rw [exists_forall_N_eq_pow_smul_top_iff_forall_baseChange φ halg]
  · refine forall_congr' fun x ↦ ?_
    rw [← Ideal.DemazureFiltration.exists_forall_N_eq_maximalIdeal_pow_smul_top_iff,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (irreducible p)]
  · refine Set.eq_univ_of_forall fun q ↦ ?_
    obtain ⟨x, hx⟩ := hφ q
    -- `q` is the kernel of `φ x`, the preimage of the zero ideal of the field `K x`.
    exact Set.mem_iUnion.2 ⟨x, ⊥, PrimeSpectrum.ext (by
      rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_bot, ← RingHom.ker_eq_comap_bot, hx])⟩

end TauCeti.WittVector
