/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import TauCeti.RingTheory.Finiteness.Nakayama.Basic
public import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-!
# Smoothness away from an element, from unramified maps to affine space

Let `B` be an algebra of finite type over a ring `R`, and `B → k` a point with values in a field.
If the cotangent space `k ⊗[B] Ω[B⁄R]` at that point has dimension at most `d`, then `d` elements
`z` of `B` make `B` unramified at the point over the polynomial ring `R[X₁, …, X_d]` (`X i ↦ z i`),
so that after inverting some `f` nonzero at the point, `B[1/f]` is a quotient of a standard étale
`R[X₁, …, X_d]`-algebra (`Algebra.exists_standardEtale_away_of_finrank_cotangent_le`). If moreover
`R` is a normal domain and `R[X₁, …, X_d]` embeds into a domain `V` through `B[1/f]`, a further
localisation is standard smooth of relative dimension `d` over `R`
(`Algebra.exists_isStandardSmoothOfRelativeDimension_away`).

## Main results

* `Algebra.exists_etale_away_of_faithfulSMul`: a quotient `S` of a standard étale algebra over a
  normal domain `A`, with a map to a domain `V` in which `A` embeds, becomes étale over `A` after
  inverting some `g` whose image in `V` is a unit.
* `KaehlerDifferential.span_range_tmul_D`,
  `KaehlerDifferential.exists_span_range_tmul_D_eq_top_of_finrank_le`: the differentials of elements
  of `B` span the cotangent space at a point, and `d` of them do when its dimension is at most `d`.
* `Algebra.isUnramifiedAt_of_span_range_tmul_D_eq_top`: if the differentials of elements coming
  from `A` span the cotangent space over `R` at a point, then `B` is unramified over `A` there.
* `Algebra.exists_standardEtale_away_of_finrank_cotangent_le`,
  `Algebra.exists_isStandardSmoothOfRelativeDimension_away`: the two statements above.
* `Algebra.FormallyUnramified.eq_inlHom_comp_of_snd_algebraMap_eq_zero`: a ring map from a formally
  unramified `A`-algebra to a trivial square-zero extension `K ⊕ M` whose `M`-component vanishes on
  `A` is the constant lift of its projection to `K`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/SmoothnessCriterion.lean` (`New.Variety.exists_etale_away_of_faithful`,
`New.Variety.span_tmul_differential`, `New.Variety.exists_span_differentials`,
`New.Variety.isUnramifiedAt_of_span_differentials`,
`New.Variety.exists_isStandardSmoothOfRelativeDimension_away`,
`New.Variety.exists_standardEtale_away_of_finrank_cotangent_le`,
`New.Variety.eq_inl_comp_fst_of_formallyUnramified`).
-/

public section

open Polynomial TensorProduct KaehlerDifferential IsLocalization.Away Localization

namespace Algebra

/-- Let `P` be a standard étale presentation of `R` over `A`, `π : R → S` an `A`-algebra map, and
`y` the image of the generator in an `S`-algebra `V`. If `minpoly A y` divides every polynomial
vanishing at `y` and `P.f = minpoly A y * q`, then `q(P.x)` kills the kernel of `π`. -/
private lemma aeval_mul_eq_zero_of_map_eq_zero {A R S V : Type*} [CommRing A]
    [CommRing R] [CommRing S] [CommRing V] [Algebra A R] [Algebra A S] [Algebra A V] [Algebra S V]
    [IsScalarTower A S V] (P : StandardEtalePresentation A R) (π : R →ₐ[A] S) {q : A[X]}
    (root_iff : ∀ a : A[X], a.aeval (algebraMap S V (π P.x)) = 0 ↔
      minpoly A (algebraMap S V (π P.x)) ∣ a)
    (hq : P.f = minpoly A (algebraMap S V (π P.x)) * q) {c : R} (hc : π c = 0) :
    q.aeval P.x * c = 0 := by
  -- up to a unit, `c` is a polynomial `a(P.x)`; here `a(y) = 0`, so `P.f` divides `q * a`
  obtain ⟨a, n, ha⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x c
  obtain ⟨b, rfl⟩ : minpoly A (algebraMap S V (π P.x)) ∣ a := by
    rw [← root_iff, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algHom_apply, ← ha]
    simp [hc]
  rw [← (P.hasMap.2.pow n).mul_left_eq_zero]
  calc
    _ = (P.f * b).aeval P.x := by rw [mul_assoc, ha, hq, ← map_mul, mul_left_comm, mul_assoc]
    _ = 0 := by simp [P.hasMap.1]

/-- Let `S` be a quotient of a standard étale algebra over a normal domain `A`, with a map to a
domain `V` in which `A` embeds. Then `S` is étale over `A` after inverting some `g` whose image in
`V` is a unit. -/
theorem exists_etale_away_of_faithfulSMul {A S V : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing S] [CommRing V] [IsDomain V] [Algebra A S] [Algebra A V]
    [Algebra S V] [IsScalarTower A S V] [FaithfulSMul A V] (C : StandardEtalePair A)
    (π : C.Ring →ₐ[A] S) (hπ : Function.Surjective π) :
    ∃ g : S, IsUnit (algebraMap S V g) ∧ Algebra.Etale A (Away g) := by
  -- The image `y` in `V` of the generator `P.x` is a simple root of the monic `P.f`. By normality
  -- `P.f = minpoly A y * q`, and inverting `q(P.x)` kills the kernel of `π`.
  obtain ⟨⟨P⟩⟩ : IsStandardEtale A C.Ring := inferInstance
  set y : V := algebraMap S V (π P.x)
  have hy : P.HasMap y := (P.hasMap.map π).map (IsScalarTower.toAlgHom A S V)
  have root_iff (a : A[X]) : a.aeval y = 0 ↔ minpoly A y ∣ a :=
    minpoly.isIntegrallyClosed_dvd_iff ⟨P.f, P.monic_f, hy.1⟩ a
  obtain ⟨q, hq⟩ : minpoly A y ∣ P.f := (root_iff P.f).mp hy.1
  obtain ⟨-, q_unit⟩ : IsUnit ((minpoly A y).derivative.aeval y) ∧ IsUnit (q.aeval y) := by
    simpa [hq] using hy.isUnit_derivative_f
  have bij : Function.Bijective (awayMapₐ π (q.aeval P.x)) :=
    ⟨awayMap_injective_iff.mpr fun c hc ↦
        ⟨1, by simpa using aeval_mul_eq_zero_of_map_eq_zero P π root_iff hq hc⟩,
      mapₐ_surjective_of_surjective _ hπ⟩
  -- the image of `π (q.aeval P.x)` in `V` is `q(y)`, a unit
  refine ⟨π (q.aeval P.x), ?_, .of_equiv (.ofBijective _ bij)⟩
  rwa [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algHom_apply] at q_unit

end Algebra

namespace KaehlerDifferential

/-- The differentials of elements of `B` span the cotangent space `k ⊗[B] Ω[B⁄R]` over a
`B`-algebra `k`. -/
theorem span_range_tmul_D (R : Type*) {B : Type*} (k : Type*) [CommRing R] [CommRing B]
    [CommRing k] [Algebra R B] [Algebra B k] :
    Submodule.span k (Set.range fun b : B ↦ (1 : k) ⊗ₜ[B] D R B b) = ⊤ := by
  have : (Set.range fun b : B ↦ (1 : k) ⊗ₜ[B] D R B b) =
      TensorProduct.mk B k Ω[B⁄R] 1 '' Set.range (D R B) := by
    ext; simp
  rw [this, ← Submodule.baseChange_span, span_range_derivation, Submodule.baseChange_top]

/-- If the cotangent space `k ⊗[B] Ω[B⁄R]` at a point of `B` with values in a field `k` has
dimension at most `d`, then the differentials of `d` elements of `B` span it. -/
theorem exists_span_range_tmul_D_eq_top_of_finrank_le {R k B : Type*} [CommRing R] [CommRing B]
    [Field k] [Algebra R B] [Algebra B k] [Algebra.FiniteType R B] {d : ℕ}
    (h_le : Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d) :
    ∃ z : Fin d → B,
      Submodule.span k (Set.range fun i ↦ (1 : k) ⊗ₜ[B] D R B (z i)) = ⊤ := by
  -- Choose a basis among the differentials; it has at most `d` elements, so pad it to `Fin d`.
  let diff : B → k ⊗[B] Ω[B⁄R] := fun y ↦ 1 ⊗ₜ[B] D R B y
  obtain ⟨ι, x, -, span_x, indep⟩ := exists_linearIndependent' k diff
  have : Finite ι := indep.finite
  let := Fintype.ofFinite ι
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using indep.fintype_card_le_finrank.trans h_le)
  obtain ⟨z, rfl⟩ : ∃ z : Fin d → B, z ∘ e = x := e.injective.surjective_comp_right x
  refine ⟨z, top_unique ((span_x.trans (span_range_tmul_D R k)).ge.trans ?_)⟩
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ ⟨e i, rfl⟩)

end KaehlerDifferential

namespace Algebra

attribute [local instance] RingHom.ker_isPrime in
/-- Let `B` be of finite type over an `R`-algebra `A`, and `B → k` a point with values in a field.
If the differentials over `R` of elements coming from `A` span the cotangent space
`k ⊗[B] Ω[B⁄R]`, then `B` is unramified over `A` at the point. -/
theorem isUnramifiedAt_of_span_range_tmul_D_eq_top {R A B k : Type*} {ι : Sort*} [CommRing R]
    [CommRing A] [CommRing B] [Field k] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Algebra B k] [Algebra.FiniteType A B] (x : ι → A)
    (hx : Submodule.span k
      (Set.range fun i ↦ (1 : k) ⊗ₜ[B] D R B (algebraMap A B (x i))) = ⊤) :
    IsUnramifiedAt A (RingHom.ker (algebraMap B k)) := by
  -- The surjection onto the relative cotangent space over `A` kills the spanning differentials.
  let pr : k ⊗[B] Ω[B⁄R] →ₗ[k] k ⊗[B] Ω[B⁄A] := (KaehlerDifferential.map R A B B).baseChange k
  have h_pr_zero : pr = 0 := LinearMap.ext_on_range hx (by simp [pr])
  have h_pr_surj : Function.Surjective pr :=
    LinearMap.baseChange_surjective k (KaehlerDifferential.map_surjective R A B)
  have h_fibre : Subsingleton (k ⊗[B] Ω[B⁄A]) :=
    not_nontrivial_iff_subsingleton.mp fun _ ↦
      LinearMap.ne_zero_of_surjective h_pr_surj h_pr_zero
  -- Nakayama gives an annihilator of the relative differentials that is nonzero at the point.
  obtain ⟨g, hg, h_ann⟩ := Module.exists_algebraMap_ne_zero_and_smul_eq_zero h_fibre
  have : (⟨RingHom.ker (algebraMap B k), inferInstance⟩ : PrimeSpectrum B) ∈
      unramifiedLocus A B := by
    rw [unramifiedLocus_eq_compl_support]
    refine fun hp ↦ hg ?_
    have h_mem := Module.mem_support_iff_of_finite.mp hp (Module.mem_annihilator.mpr h_ann)
    simpa [RingHom.mem_ker] using h_mem
  exact this

attribute [local instance] RingHom.ker_isPrime in
/-- If `B` is of finite type over `R` and the cotangent space `k ⊗[B] Ω[B⁄R]` at a point with
values in a field `k` has dimension at most `d`, then for some `z : Fin d → B` and some `f : B`
nonzero at the point, `B[1/f]` is a quotient of a standard étale algebra over `R[X₁, …, X_d]`,
which acts on `B` by `X i ↦ z i`. -/
theorem exists_standardEtale_away_of_finrank_cotangent_le {d : ℕ} {R B k : Type*} [CommRing R]
    [CommRing B] [Field k] [Algebra R B] [Algebra B k] [Algebra.FiniteType R B]
    (h_cot : Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d) :
    ∃ (z : Fin d → B) (f : B), algebraMap B k f ≠ 0 ∧
      letI : Algebra (MvPolynomial (Fin d) R) B := (MvPolynomial.aeval z).toRingHom.toAlgebra
      ∃ (C : StandardEtalePair (MvPolynomial (Fin d) R))
        (π : C.Ring →ₐ[MvPolynomial (Fin d) R] Away f), Function.Surjective π := by
  obtain ⟨z, z_span⟩ := KaehlerDifferential.exists_span_range_tmul_D_eq_top_of_finrank_le h_cot
  let : Algebra (MvPolynomial (Fin d) R) B := (MvPolynomial.aeval z).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin d) R) B :=
    .of_algebraMap_eq fun r ↦ (MvPolynomial.aeval z).commutes r |>.symm
  have : FiniteType (MvPolynomial (Fin d) R) B :=
    .of_restrictScalars_finiteType R (MvPolynomial (Fin d) R) B
  have unram : IsUnramifiedAt (MvPolynomial (Fin d) R) (RingHom.ker (algebraMap B k)) :=
    isUnramifiedAt_of_span_range_tmul_D_eq_top (R := R) MvPolynomial.X
      (by simpa [RingHom.algebraMap_toAlgebra] using z_span)
  obtain ⟨f, hf, C, π, hπ⟩ := unram.exists_hasStandardEtaleSurjectionOn
  exact ⟨z, f, hf, C, π, hπ⟩

/-- Let `R` be a normal domain, and let `S` be a quotient of a standard étale algebra over the
polynomial ring `R[X₁, …, X_d]`, with a map to a domain `V` in which `R[X₁, …, X_d]` embeds. Then
`S` is standard smooth of relative dimension `d` over `R` after inverting some `g` whose image in
`V` is a unit. -/
theorem exists_isStandardSmoothOfRelativeDimension_away {R S V : Type*} {d : ℕ}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [CommRing V] [IsDomain V]
    [Algebra R S] [Algebra (MvPolynomial (Fin d) R) S] [IsScalarTower R (MvPolynomial (Fin d) R) S]
    [Algebra (MvPolynomial (Fin d) R) V] [Algebra S V] [IsScalarTower (MvPolynomial (Fin d) R) S V]
    (h_inj : Function.Injective (algebraMap (MvPolynomial (Fin d) R) V))
    (C : StandardEtalePair (MvPolynomial (Fin d) R)) (π : C.Ring →ₐ[MvPolynomial (Fin d) R] S)
    (hπ : Function.Surjective π) :
    ∃ g : S, IsUnit (algebraMap S V g) ∧
      Algebra.IsStandardSmoothOfRelativeDimension d R (Away g) := by
  have : FaithfulSMul (MvPolynomial (Fin d) R) V :=
    (faithfulSMul_iff_algebraMap_injective _ V).2 h_inj
  obtain ⟨g, g_unit, g_etale⟩ := exists_etale_away_of_faithfulSMul (V := V) C π hπ
  rw [Etale.iff_isStandardSmoothOfRelativeDimension_zero] at g_etale
  refine ⟨g, g_unit, ?_⟩
  simpa using IsStandardSmoothOfRelativeDimension.trans d 0 R (MvPolynomial (Fin d) R) (Away g)

/-- A ring map `θ` from a formally unramified `A`-algebra `B` to a trivial square-zero extension
`K ⊕ M` whose `M`-component vanishes on the image of `A` is the constant lift of its projection to
`K`. -/
theorem FormallyUnramified.eq_inlHom_comp_of_snd_algebraMap_eq_zero {A B K M : Type*} [CommRing A]
    [CommRing B] [CommRing K] [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    [Algebra A B] [FormallyUnramified A B] (θ : B →+* TrivSqZeroExt K M)
    (hθ : ∀ a : A, (θ (algebraMap A B a)).snd = 0) :
    θ = (TrivSqZeroExt.inlHom K M).comp ((TrivSqZeroExt.fstHom K K M).toRingHom.comp θ) := by
  let : Algebra A (TrivSqZeroExt K M) := (θ.comp (algebraMap A B)).toAlgebra
  let θ₀ : B →ₐ[A] TrivSqZeroExt K M :=
    { toRingHom := (TrivSqZeroExt.inlHom K M).comp ((TrivSqZeroExt.fstHom K K M).toRingHom.comp θ)
      commutes' := fun a ↦ TrivSqZeroExt.ext rfl (hθ a).symm }
  have θ_eq : θ₀ = { toRingHom := θ, commutes' := fun _ ↦ rfl } :=
    FormallyUnramified.ext' _ ⟨2, TrivSqZeroExt.kerIdeal_sq K M⟩ _ _ fun y ↦ by simp [θ₀]
  exact congrArg AlgHom.toRingHom θ_eq.symm

end Algebra
