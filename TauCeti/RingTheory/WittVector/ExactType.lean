/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.RingTheory.Filtration.Demazure
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.Filtration.Demazure.BaseChange
import TauCeti.RingTheory.Filtration.Demazure.ExactType
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Perfect.Basic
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
(`WittVector.exists_demazureFiltration_N_eq_iff_forall_nonempty_linearEquiv`). The points may be
any family of perfect fields under which every prime of `R` is a kernel, so the condition does not
depend on the choice of a perfect field at each prime. More generally, exact type is local for
families of reduced `R`-algebras that are jointly surjective on spectra
(`WittVector.exists_demazureFiltration_N_eq_iff_forall_baseChange`). These statements are special
cases of `Ideal.DemazureFiltration.exists_forall_N_eq_pow_smul_top_iff_forall_baseChange`.

A module of constant type `μ` has exactly one Demazure filtration of type `μ`, also after base
change to any reduced ring `S`
(`WittVector.nonempty_unique_demazureFiltration_baseChange`). For `Q = W(R)ⁿ ⧸ Λ`, this is the
statement on points that the Demazure resolution of the locus of type `≤ μ` in the Witt vector
affine Grassmannian is an isomorphism over the locus of exact type `μ`; the resolution itself is not
constructed here.

Perfectness of `R` cannot be dropped. Let `R` be a field of characteristic `p` that is not perfect,
`K` its perfect closure, and `Q = R` as a `W(R)`-module. Then `W(K) ⊗ Q ≃ W(K) ⧸ p`, but `Q` is not
projective over `W(R) ⧸ p`, which is larger than `R`.

## Main results

* `WittVector.exists_demazureFiltration_N_eq_iff_forall_baseChange`: exact type can be checked after
  base change to a jointly surjective family of reduced `R`-algebras.
* `WittVector.exists_demazureFiltration_N_eq_iff_forall_nonempty_linearEquiv`: the `p`-adic
  filtration of `Q` is a Demazure filtration of type `μ` exactly when `Q` has type `μ` at every
  point.
* `Ideal.DemazureFiltration.finite_projective_rankAtStalk_gradedPiece`: the graded pieces of a
  Demazure filtration over `W(R)` are finite projective `R`-modules of rank `#{j | i < μ j}`.
* `WittVector.exists_demazureFiltration_N_eq_baseChange`: exact type is preserved by base change.
* `WittVector.nonempty_unique_demazureFiltration_baseChange`: a module of exact type `μ` has a
  unique Demazure filtration of type `μ` after any such base change.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §7 (7.1–7.13).
-/

public section

open Function IsLocalRing Module TensorProduct

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

/-- For a reduced ring `S` and any algebra structure of `W(S)` over `W(R)`, the map
`W(S) ⊗ (p) → W(S) ⊗ W(R)` is injective, because `W(S)` has no `p`-torsion. -/
private theorem lTensor_subtype_span_p_injective {S : Type*} [CommRing S] [IsReduced S]
    [Algebra (𝕎 R) (𝕎 S)] :
    Injective ((Ideal.span {(p : 𝕎 R)}).subtype.lTensor (𝕎 S)) := by
  refine (LinearMap.lTensor_inj_iff_rTensor_inj _ _).2
    (IsSMulRegular.span_singleton_subtype_rTensor_injective ?_)
  rw [← isSMulRegular_algebraMap_iff (𝕎 S), map_natCast,
    TauCeti.isSMulRegular_iff_mem_nonZeroDivisors]
  exact p_mem_nonZeroDivisors_of_isReduced

/-- Every algebra map `W(R) → W(S)` sends the ideal `(p)` to `(p)`. -/
private theorem map_span_p {S : Type*} [CommRing S] [Algebra (𝕎 R) (𝕎 S)] :
    (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) (𝕎 S)) = Ideal.span {(p : 𝕎 S)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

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
theorem exists_demazureFiltration_N_eq_baseChange :
    ∃ F : (Ideal.span {(p : 𝕎 S)}).DemazureFiltration μ (𝕎 S ⊗[𝕎 R] Q),
      ∀ i, F.N i = Ideal.span {(p : 𝕎 S)} ^ i • ⊤ := by
  obtain ⟨F, hF⟩ := h
  rw [← map_span_p (R := R)]
  exact ⟨_, F.baseChange_N_eq_pow_smul_top lTensor_subtype_span_p_injective hF⟩

/-- **Uniqueness over the exact type.** If the `p`-adic filtration of the `W(R)`-module `Q` is a
Demazure filtration of type `μ`, then for every reduced ring `S` and every algebra structure of
`W(S)` over `W(R)`, the module `W(S) ⊗ Q` carries exactly one Demazure filtration of type `μ`. -/
theorem nonempty_unique_demazureFiltration_baseChange :
    Nonempty (Unique ((Ideal.span {(p : 𝕎 S)}).DemazureFiltration μ (𝕎 S ⊗[𝕎 R] Q))) := by
  obtain ⟨F, hF⟩ := exists_demazureFiltration_N_eq_baseChange h S
  exact ⟨F.uniqueOfForallNEqPowSmulTop hF⟩

end BaseChange

variable [CharP R p] [PerfectRing R p]

/-- **The graded pieces over `R`.** Over a perfect ring `R` of characteristic `p`, made a
`W(R)`-algebra through the zeroth Witt coefficient, the graded pieces `N i ⧸ N (i + 1)` of a
Demazure filtration of type `μ` of a `W(R)`-module are finite projective `R`-modules of rank
`#{j | i < μ j}`. Since `p` kills a graded piece, it is its own base change to `R`. -/
theorem _root_.Ideal.DemazureFiltration.finite_projective_rankAtStalk_gradedPiece
    (F : (Ideal.span {(p : 𝕎 R)}).DemazureFiltration μ Q) [Algebra (𝕎 R) R]
    (hR : algebraMap (𝕎 R) R = constantCoeff) (i : ℕ) :
    Module.Finite R (R ⊗[𝕎 R] F.GradedPiece i) ∧ Module.Projective R (R ⊗[𝕎 R] F.GradedPiece i) ∧
      ∀ q, rankAtStalk (R := R) (R ⊗[𝕎 R] F.GradedPiece i) q = Finset.card {j | i < μ j} := by
  -- `R` is `W(R) ⧸ p`, over which the graded pieces are finite projective by definition.
  let : Algebra (𝕎 R ⧸ Ideal.span {(p : 𝕎 R)}) R := (quotientPEquiv (p := p)).toRingHom.toAlgebra
  have : IsScalarTower (𝕎 R) (𝕎 R ⧸ Ideal.span {(p : 𝕎 R)}) R := .of_algebraMap_eq fun x ↦ by
    -- The algebra map of `R` over `W(R) ⧸ p` is `quotientPEquiv`, by the definition above.
    rw [hR]
    exact (quotientPEquiv_mk x).symm
  have := F.finite_gr i
  have := F.projective_gr i
  let e := AlgebraTensorModule.cancelBaseChange (𝕎 R) (𝕎 R ⧸ Ideal.span {(p : 𝕎 R)}) R R
    (F.GradedPiece i)
  refine ⟨.equiv e, .of_equiv' e, fun q ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv e, rankAtStalk_baseChange, F.rankAtStalk_gr]

variable [Module.Finite (WittVector p R) Q]

/-- **Exact type is local on `Spec R`.** Let `R` be a perfect ring of characteristic `p`, `Q` a
finite `W(R)`-module and `φ x : R → S x` a family of ring maps to reduced rings that is jointly
surjective on spectra. The `p`-adic filtration of `Q` is a Demazure filtration of type `μ` exactly
when that of `W(S x) ⊗ Q` is one for every `x`. -/
theorem exists_demazureFiltration_N_eq_iff_forall_baseChange {X : Type*} {S : X → Type*}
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
    (fun x ↦ 𝕎 (S x)) (fun _ ↦ lTensor_subtype_span_p_injective) ?_]
  · exact forall_congr' fun x ↦ by rw [map_span_p]
  · intro P hP
    -- A prime of `W(R)` containing `p` is the preimage of a prime `q` of `R`, and a prime of `S x`
    -- above `q` gives one of `W(S x)` above `P`.
    obtain ⟨q, rfl⟩ : P ∈ Set.range (PrimeSpectrum.comap (constantCoeff (p := p) (R := R))) := by
      rwa [range_comap_of_surjective _ _ (constantCoeff_surjective p), ker_constantCoeff]
    obtain ⟨x, q', rfl⟩ := Set.mem_iUnion.1 (hφ.symm ▸ Set.mem_univ q)
    refine Set.mem_iUnion.2 ⟨x, q'.comap constantCoeff, ?_⟩
    have hcomp : (constantCoeff (p := p)).comp (map (φ x)) = (φ x).comp constantCoeff :=
      RingHom.ext fun a ↦ by simp only [RingHom.comp_apply, constantCoeff_apply, map_coeff]
    rw [halg, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hcomp]

/-- **Modules of constant type.** Let `R` be a perfect ring of characteristic `p`, `Q` a finite
`W(R)`-module, and `φ x : R → K x` ring maps to perfect fields such that every prime of `R` is the
kernel of some `φ x`, for instance the residue fields of `R`. The `p`-adic filtration of `Q` is a
Demazure filtration of type `μ` exactly when `W(K x) ⊗ Q ≃ ∏ j, W(K x) ⧸ p ^ μ j` for every `x`.

So if `Q` has type `μ` at every point of `Spec R`, then `p ^ i Q = 0` once `i` bounds every part of
`μ`, and the modules `p ^ i Q ⧸ p ^ (i + 1) Q` are finite projective over `R` of rank
`#{j | i < μ j}` (`Ideal.DemazureFiltration.finite_projective_rankAtStalk_gradedPiece`). -/
theorem exists_demazureFiltration_N_eq_iff_forall_nonempty_linearEquiv {X : Type*} {K : X → Type*}
    [∀ x, Field (K x)] [∀ x, CharP (K x) p] [∀ x, PerfectRing (K x) p]
    [∀ x, Algebra (𝕎 R) (𝕎 (K x))] (φ : ∀ x, R →+* K x)
    (halg : ∀ x, algebraMap (𝕎 R) (𝕎 (K x)) = map (φ x))
    (hφ : ∀ q : PrimeSpectrum R, ∃ x, RingHom.ker (φ x) = q.asIdeal) :
    (∃ F : (Ideal.span {(p : 𝕎 R)}).DemazureFiltration μ Q,
        ∀ i, F.N i = Ideal.span {(p : 𝕎 R)} ^ i • ⊤) ↔
      ∀ x, Nonempty (𝕎 (K x) ⊗[𝕎 R] Q ≃ₗ[𝕎 (K x)] ∀ j, 𝕎 (K x) ⧸ maximalIdeal (𝕎 (K x)) ^ μ j) := by
  rw [exists_demazureFiltration_N_eq_iff_forall_baseChange φ halg]
  · refine forall_congr' fun x ↦ ?_
    rw [← Ideal.DemazureFiltration.exists_forall_N_eq_maximalIdeal_pow_smul_top_iff,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (irreducible p)]
  · refine Set.eq_univ_of_forall fun q ↦ ?_
    obtain ⟨x, hx⟩ := hφ q
    exact Set.mem_iUnion.2 ⟨x, ⊥, PrimeSpectrum.ext hx⟩

end WittVector
