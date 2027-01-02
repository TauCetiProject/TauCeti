/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
public import TauCeti.Algebra.Module.Torsion.LocalizationAway
public import TauCeti.RingTheory.Valuation.ValuationRing.Free
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Coherent.Bezout

/-!
# Finitely presented modules over a ring with a regular element modulo which it is a valuation ring

Let `π` be a nonzerodivisor of a commutative ring `R` such that `V = R ⧸ (π)` is a valuation ring.
The example to keep in mind is `R = W(V)` and `π = p` for a perfect valuation ring `V` of
characteristic `p`, in particular `A_inf = W(O_C♭)`. Such an `R` need not be coherent, but the
quotients `R ⧸ (π ^ n)` are, and this controls the finitely presented `R`-modules `M` such that
`M[1/π]` is projective over `R[1/π]`: they have finite resolutions by finitely generated projective
modules, and so do their torsion submodules, which are finitely presented and killed by a power
of `π`.

The proof splits a surjection `f : F → M` from a finite free module up to a power of `π`, by
`σ : M → F`. The kernel of `σ` is the torsion `T` of `M`, and `(x, k) ↦ σ x + k` embeds
`(M ⧸ T) × ker f` into `F` with a finitely presented cokernel killed by a power of `π`. Modules of
the latter kind are successive extensions of finitely presented `V`-modules, which have projective
dimension at most `1` over `V` and so at most `2` over `R`.

## Main results

* `TauCeti.Module.IsFPD.of_finitePresentation_of_valuationRing`: finitely presented modules over a
  valuation ring have resolutions of length at most `1`.
* `TauCeti.Module.IsCoherent.of_isTorsionBy_pow`: if `R ⧸ (π)` is a coherent ring, finitely
  presented `R`-modules killed by a power of `π` are coherent.
* `TauCeti.Module.IsFPD.of_isTorsionBy_pow`: if `R ⧸ (π)` is a valuation ring, finitely presented
  `R`-modules killed by a power of `π` have resolutions of length at most `2`.
* `TauCeti.Module.isFPD_quotient_torsion_of_projective_away`,
  `TauCeti.Module.isFPD_of_projective_away`: if moreover `M[1/π]` is projective, then `M` modulo
  torsion and `M` have resolutions of length at most `1` and `2`.
* `TauCeti.Module.finitePresentation_torsion_of_projective_away`,
  `TauCeti.Module.isFPD_torsion_of_projective_away`: the torsion submodule of `M` is finitely
  presented, with a resolution of length at most `2`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), Lemma 4.9.
-/

public section

open Submodule
open scoped TensorProduct

namespace TauCeti.Module

/-- **Finitely presented modules over a valuation ring have projective dimension at most one**:
the kernel of a surjection from a finite free module is finitely generated and torsion free, hence
free. -/
theorem IsFPD.of_finitePresentation_of_valuationRing {V N : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] [AddCommGroup N] [Module V N] [Module.FinitePresentation V N] :
    IsFPD V N 1 := by
  obtain ⟨_, f, hf⟩ := Module.Finite.exists_fin' V N
  have hK : (LinearMap.ker f).FG := Module.FinitePresentation.fg_ker f hf
  have := Module.Finite.of_fg hK
  have := free_of_fg_of_valuationRing hK
  exact (IsFPD.succ_iff_ker hf).mpr .of_projective

variable {R : Type*} [CommRing R] {π : R}

/-- **Coherence of bounded torsion.** Let `π` be a nonzerodivisor of `R` such that `R ⧸ (π)` is a
coherent ring. Then every finitely presented `R`-module killed by a power of `π` is coherent. -/
theorem IsCoherent.of_isTorsionBy_pow [IsCoherentRing (R ⧸ Ideal.span {π})]
    (hπ : π ∈ nonZeroDivisors R) {N : Type*} [AddCommGroup N] [Module R N]
    [Module.FinitePresentation R N] {n : ℕ} (hN : Module.IsTorsionBy R N (π ^ n)) :
    Module.IsCoherent R N := by
  have : Module.IsCoherent R (R ⧸ Ideal.span {π}) :=
    (Ideal.Quotient.isCoherent_iff (fg_span_singleton π)).mp ‹_›
  have := Module.IsCoherent.quotient_span_singleton_pow hπ n
  have : Module.IsCoherent R ((R ⧸ Ideal.span {π ^ n}) ⊗[R] N) :=
    Module.IsCoherent.tensorProduct_of_left
  -- `N` is its own base change to `R ⧸ (π ^ n)`.
  refine .of_equiv (LinearEquiv.ofBijective _
    (TensorProduct.mk_one_bijective_of_ker_le_annihilator (M := N) (S := R ⧸ Ideal.span {π ^ n})
      Ideal.Quotient.mk_surjective ?_)).symm
  rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, Ideal.span_singleton_le_iff_mem,
    Module.mem_annihilator]
  exact fun x ↦ @hN x

variable [IsDomain (R ⧸ Ideal.span {π})] [ValuationRing (R ⧸ Ideal.span {π})]

/-- A finitely presented `R`-module killed by `π` has projective dimension at most `2` over `R`,
one more than over the valuation ring `R ⧸ (π)`. -/
private theorem IsFPD.of_isTorsionBy (hπ : π ∈ nonZeroDivisors R) {N : Type*} [AddCommGroup N]
    [Module R N] [Module.IsCoherent R N] (hN : Module.IsTorsionBy R N π) : IsFPD R N 2 := by
  have hN' := (Module.isTorsionBySet_span_singleton_iff π).mpr hN
  let _ : Module (R ⧸ Ideal.span {π}) N := hN'.module
  have : IsScalarTower R (R ⧸ Ideal.span {π}) N := hN'.isScalarTower
  have : Module.IsCoherent (R ⧸ Ideal.span {π}) N :=
    (Ideal.Quotient.isCoherent_iff (fg_span_singleton π)).mpr ‹_›
  have hV : IsFPD R (R ⧸ Ideal.span {π}) 1 :=
    .cokernel (f := LinearMap.lsmul R R π) (g := (Ideal.span {π}).mkQ)
      (fun _ _ h ↦ (isRegular_iff_mem_nonZeroDivisors.mpr hπ).left h)
      (LinearMap.exact_iff.mpr <| by
        ext x
        simp [Ideal.mem_span_singleton', mul_comm, eq_comm])
      (mkQ_surjective _) .of_projective (IsFPD.of_projective.mono zero_le_one)
  exact IsFPD.of_finitePresentation_of_valuationRing.trans hV

/-- **Bounded torsion modules are perfect.** Let `π` be a nonzerodivisor of `R` such that
`R ⧸ (π)` is a valuation ring. Then every finitely presented `R`-module killed by a power of `π`
has a resolution of length at most `2` by finitely generated projective modules. -/
theorem IsFPD.of_isTorsionBy_pow (hπ : π ∈ nonZeroDivisors R) {N : Type*} [AddCommGroup N]
    [Module R N] [Module.FinitePresentation R N] {n : ℕ}
    (hN : Module.IsTorsionBy R N (π ^ n)) : IsFPD R N 2 := by
  have := IsCoherent.of_isTorsionBy_pow hπ hN
  induction n generalizing N with
  | zero =>
    have : Subsingleton N := ⟨fun x y ↦ by simpa using (@hN x).trans (@hN y).symm⟩
    exact IsFPD.of_projective.mono (Nat.zero_le 2)
  | succ n ih =>
    -- Devissage along `0 → π N → N → N ⧸ π N → 0`.
    let K := LinearMap.range (LinearMap.lsmul R N π)
    have hK : Module.IsTorsionBy R K (π ^ n) := by
      rintro ⟨_, y, rfl⟩
      exact Subtype.ext (by simpa [pow_succ, mul_smul] using @hN y)
    have hQ : Module.IsTorsionBy R (N ⧸ K) π := by
      rintro ⟨y⟩
      exact (Quotient.mk_eq_zero K).mpr ⟨y, rfl⟩
    exact .extension K.injective_subtype (LinearMap.exact_subtype_mkQ K) K.mkQ_surjective
      (ih hK inferInstance) (.of_isTorsionBy hπ hQ)

section ProjectiveAway

variable {M : Type*} [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]

/-- The core of the argument, for a surjection `f : F → M` from a finite free module that is split
by `σ` up to a power of `π`: `M` modulo torsion has projective dimension at most `1`. -/
private theorem isFPD_quotient_torsion_of_comp_eq (hπ : π ∈ nonZeroDivisors R) {m n : ℕ}
    {f : (Fin m → R) →ₗ[R] M} (hf : Function.Surjective f) {σ : M →ₗ[R] (Fin m → R)}
    (hσ : f ∘ₗ σ = π ^ n • LinearMap.id) : IsFPD R (M ⧸ torsion R M) 1 := by
  have hT := torsion_eq_ker_of_comp_eq_pow_smul_id hπ hσ
  have hfσ (x : M) : f (σ x) = π ^ n • x := congr($hσ x)
  have : Module.Finite R (LinearMap.ker f) := .of_fg (Module.FinitePresentation.fg_ker f hf)
  -- `φ (x, k) = σ x + k` embeds `(M ⧸ T) × ker f` into `F = Rᵐ`.
  let φ : (M ⧸ torsion R M) × LinearMap.ker f →ₗ[R] (Fin m → R) :=
    ((torsion R M).liftQ σ hT.le).coprod (LinearMap.ker f).subtype
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun ⟨x, k⟩ h ↦ ?_
    obtain ⟨x, rfl⟩ := (torsion R M).mkQ_surjective x
    have h : σ x + k = 0 := by simpa [φ] using h
    have hx : x ∈ torsion R M := by
      rw [torsion_eq_torsionBy_pow_of_comp_eq_pow_smul_id hπ hσ, mem_torsionBy_iff, ← hfσ]
      simpa [LinearMap.mem_ker.mp k.property] using congrArg f h
    have hk : (k : Fin m → R) = 0 := by simpa [LinearMap.mem_ker.mp (hT ▸ hx)] using h
    exact Prod.ext ((Quotient.mk_eq_zero _).mpr hx) (Subtype.ext hk)
  -- The cokernel of `φ` is killed by `π ^ n`, as `π ^ n y = σ (f y) + (π ^ n y - σ (f y))`.
  have hC : Module.IsTorsionBy R ((Fin m → R) ⧸ LinearMap.range φ) (π ^ n) := by
    rintro ⟨y⟩
    refine (Quotient.mk_eq_zero _).mpr
      ⟨((torsion R M).mkQ (f y), ⟨π ^ n • y - σ (f y), ?_⟩), ?_⟩
    · simp [hfσ]
    · simp [φ]
  have : Module.FinitePresentation R ((Fin m → R) ⧸ LinearMap.range φ) :=
    Module.finitePresentation_of_surjective _ (mkQ_surjective _)
      (by rw [ker_mkQ]; exact fg_range φ)
  have hI := (IsFPD.succ_iff_ker (mkQ_surjective _)).mp (IsFPD.of_isTorsionBy_pow hπ hC)
  rw [ker_mkQ] at hI
  exact (IsFPD.prod_iff.mp (hI.of_equiv (LinearEquiv.ofInjective φ hφ).symm)).1

variable (Rₚ : Type*) {Mₚ : Type*} [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.Away π Rₚ]
  [AddCommGroup Mₚ] [Module R Mₚ] [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ] (g : M →ₗ[R] Mₚ)
  [IsLocalizedModule (.powers π) g] [Module.Projective Rₚ Mₚ]

include Rₚ g

/-- Let `π` be a nonzerodivisor of `R` such that `R ⧸ (π)` is a valuation ring, and `M` a finitely
presented `R`-module such that `M[1/π]` is projective over `R[1/π]`. Then the quotient of `M` by its
torsion submodule has a resolution of length at most `1` by finitely generated projective
modules. -/
theorem isFPD_quotient_torsion_of_projective_away (hπ : π ∈ nonZeroDivisors R) :
    IsFPD R (M ⧸ torsion R M) 1 := by
  obtain ⟨_, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨_, _, hσ⟩ := Module.FinitePresentation.exists_comp_eq_pow_smul_id (π := π) Rₚ g hf
  exact isFPD_quotient_torsion_of_comp_eq hπ hf hσ

/-- **The torsion is finitely presented.** Let `π` be a nonzerodivisor of `R` such that `R ⧸ (π)`
is a valuation ring, and `M` a finitely presented `R`-module such that `M[1/π]` is projective over
`R[1/π]`. Then the torsion submodule of `M` is finitely presented. -/
theorem finitePresentation_torsion_of_projective_away (hπ : π ∈ nonZeroDivisors R) :
    Module.FinitePresentation R (torsion R M) := by
  obtain ⟨n, hn⟩ := exists_torsion_eq_torsionBy_pow hπ Rₚ g
  have := (isFPD_quotient_torsion_of_projective_away Rₚ g
    hπ).isPseudoCoherentOver.finitePresentation le_top
  have : Module.Finite R (torsion R M) := .of_fg <| by
    simpa using Module.FinitePresentation.fg_ker (torsion R M).mkQ (mkQ_surjective _)
  -- `T` embeds into the coherent module `M ⧸ π ^ n M`.
  let K := LinearMap.range (LinearMap.lsmul R M (π ^ n))
  have : Module.FinitePresentation R (M ⧸ K) :=
    Module.finitePresentation_of_surjective _ K.mkQ_surjective (by rw [ker_mkQ]; exact fg_range _)
  have hK : Module.IsTorsionBy R (M ⧸ K) (π ^ n) := by
    rintro ⟨y⟩
    exact (Quotient.mk_eq_zero K).mpr ⟨y, rfl⟩
  have := IsCoherent.of_isTorsionBy_pow hπ hK
  have : Module.IsCoherent R (torsion R M) := by
    refine .of_injective (K.mkQ ∘ₗ (torsion R M).subtype) ((injective_iff_map_eq_zero _).mpr ?_)
    rintro ⟨x, hx⟩ h
    obtain ⟨y, rfl⟩ := (Quotient.mk_eq_zero K).mp h
    have hy : y ∈ torsion R M := (mem_torsion_iff y).mpr
      ⟨⟨π ^ n * π ^ n, mul_mem (pow_mem hπ n) (pow_mem hπ n)⟩, by
        rw [hn] at hx
        simpa [Submonoid.smul_def, mul_smul] using hx⟩
    rw [hn] at hy
    exact Subtype.ext hy
  infer_instance

/-- **The torsion is perfect.** Let `π` be a nonzerodivisor of `R` such that `R ⧸ (π)` is a
valuation ring, and `M` a finitely presented `R`-module such that `M[1/π]` is projective over
`R[1/π]`. Then the torsion submodule of `M` has a resolution of length at most `2` by finitely
generated projective modules. -/
theorem isFPD_torsion_of_projective_away (hπ : π ∈ nonZeroDivisors R) :
    IsFPD R (torsion R M) 2 := by
  obtain ⟨n, hn⟩ := exists_torsion_eq_torsionBy_pow hπ Rₚ g
  have := finitePresentation_torsion_of_projective_away Rₚ g hπ
  exact .of_isTorsionBy_pow hπ (n := n) fun x ↦ Subtype.ext (hn.le x.property)

/-- **Perfectness.** Let `π` be a nonzerodivisor of `R` such that `R ⧸ (π)` is a valuation ring.
Then every finitely presented `R`-module `M` such that `M[1/π]` is projective over `R[1/π]` has a
resolution of length at most `2` by finitely generated projective modules. -/
theorem isFPD_of_projective_away (hπ : π ∈ nonZeroDivisors R) : IsFPD R M 2 :=
  .extension (torsion R M).injective_subtype (LinearMap.exact_subtype_mkQ _) (mkQ_surjective _)
    (isFPD_torsion_of_projective_away Rₚ g hπ)
    ((isFPD_quotient_torsion_of_projective_away Rₚ g hπ).mono one_le_two)

end ProjectiveAway

end TauCeti.Module
