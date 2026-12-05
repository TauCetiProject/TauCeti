/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.NumberTheory.NumberField.FinitePlace.PadicEmbedding
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Places of the algebraic closure induced by embeddings into `PadicAlgCl p`

The ring of integers `PadicAlgCl.integerValuationSubring p` of the algebraic closure
`PadicAlgCl p` of `ℚ_[p]`, and the places of `AlgebraicClosure K` for a number
field `K` that arise from it: every place of `AlgebraicClosure K` above a finite
place `v` of `K` is the pullback of `integerValuationSubring p` along an embedding
`AlgebraicClosure K →+* PadicAlgCl p`, where `p` is the rational prime below `v`.
The pullback along an embedding lies over the prime of `K`
induced by the restriction of the embedding to `K`. The embedding is
produced in two steps: an embedding of `K` inducing `v` is built from the normal closure
of `K` in `AlgebraicClosure K`, whose Galois group permutes transitively the
primes above `p`; it then extends to `AlgebraicClosure K` by algebraic closedness,
and the pullback place is moved onto any
prescribed place above `v` by the transitivity of the Galois action on places.

The statements are the counterparts, for a general number field `K` and the library's
`RingHom.padicPrime` in place of a custom type of finite places, of the existence and
place clauses of `New.IsPlaceOver.exists_isCompletionEmb` in grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207
(`grh/src/Lib/ClassField/Places/DecompositionCompletion.lean`), Apache 2.0,
Copyright 2026 Anthropic, PBC. The proofs here are new.

Not in this file: the action of the decomposition group of such a place on `PadicAlgCl p`
(the identification of the decomposition group with a Galois group of `PadicAlgCl p`), and the
local field datum (uniformisers, normalised valuations, Frobenius elements) attached
to a place of `Ω`.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

namespace PadicAlgCl

/-- The ring of integers of `PadicAlgCl p`, as a valuation subring: the elements of norm at
most `1` for the `p`-adic valuation. -/
noncomputable def integerValuationSubring (p : ℕ) [Fact p.Prime] :
    ValuationSubring (PadicAlgCl p) :=
  Valued.v.valuationSubring

/-- An element of `PadicAlgCl p` lies in its ring of integers exactly when its norm is at
most `1`. -/
@[simp]
theorem mem_integerValuationSubring {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p} :
    x ∈ integerValuationSubring p ↔ ‖x‖ ≤ 1 :=
  Valued.integer.mem_iff

/-- An element of `PadicAlgCl p` is a nonunit of its ring of integers exactly when its norm
is less than `1`. -/
@[simp]
theorem mem_nonunits_integerValuationSubring {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p} :
    x ∈ (integerValuationSubring p).nonunits ↔ ‖x‖ < 1 := by
  -- unfold the definition, as in `mem_integerValuationSubring`
  change x ∈ (Valued.v.valuationSubring).nonunits ↔ ‖x‖ < 1
  rw [ValuationSubring.mem_nonunits_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring Valued.v).lt_one_iff_lt_one,
    PadicAlgCl.valuation_def, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]

/-- The ring of integers of `PadicAlgCl p` is the ring of integers of its valued-field
valuation. -/
theorem integers_integerValuationSubring {p : ℕ} [Fact p.Prime] :
    Valuation.Integers (Valued.v : Valuation (PadicAlgCl p) _)
      (integerValuationSubring p).toSubring :=
  Valuation.integer.integers _

end PadicAlgCl

section Embedding

variable {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
  {v : HeightOneSpectrum (𝓞 K)}

namespace AlgHom

/-- **Transitivity step for embeddings into `PadicAlgCl p`.** Let `N` be a finite Galois
extension of `ℚ`. Any prime of `𝓞 N` above the rational prime `p` is the Galois conjugate
of the prime induced by any embedding of `N` into `PadicAlgCl p`: the Galois group permutes
the primes above `p` transitively. -/
theorem exists_algEquiv_smul_padicPrime_asIdeal_eq {N : Type*} [Field N] [Algebra ℚ N]
    [NumberField N] [IsGalois ℚ N] (ι₀ : N →ₐ[ℚ] PadicAlgCl p)
    {P₁ : Ideal (𝓞 N)} [P₁.IsPrime] (hP₁ : (p : 𝓞 N) ∈ P₁) :
    ∃ γ : N ≃ₐ[ℚ] N, γ • (ι₀.toRingHom.padicPrime p).asIdeal = P₁ := by
  have hP₀over : (ι₀.toRingHom.padicPrime p).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (TauCeti.NumberField.liesOver_span_natCast_iff Ideal.IsPrime.ne_top').mpr
      (RingHom.natCast_p_mem_padicPrime ι₀.toRingHom p)
  have hP₁over : P₁.LiesOver (Ideal.span {(p : ℤ)}) :=
    (TauCeti.NumberField.liesOver_span_natCast_iff Ideal.IsPrime.ne_top').mpr hP₁
  have hgal : IsGaloisGroup (N ≃ₐ[ℚ] N) ℤ (𝓞 N) :=
    IsGaloisGroup.of_isFractionRing (N ≃ₐ[ℚ] N) ℤ (𝓞 N) ℚ N
  exact Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)})
    (ι₀.toRingHom.padicPrime p).asIdeal P₁ (N ≃ₐ[ℚ] N)

end AlgHom

/-- **An embedding of `K` into `PadicAlgCl p` inducing a given place above `p`.** For every
finite place `v` of a number field `K` lying above the rational prime `p`, there is a
ring homomorphism `σ : K →+* PadicAlgCl p` whose induced prime (`RingHom.padicPrime`) is `v`. -/
theorem TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃ σ : K →+* PadicAlgCl p, σ.padicPrime p = v := by
  -- The embedding is the restriction to `K` of an embedding of the normal closure
  -- of `K` in its algebraic closure, corrected by a Galois automorphism of the
  -- normal closure so that it induces `v`.
  -- the normal closure of `K` in its algebraic closure, as a type
  set N := ↥(IntermediateField.normalClosure ℚ K (AlgebraicClosure K))
  have : NumberField N := NumberField.of_module_finite ℚ N
  let ιK : K →ₐ[ℚ] N :=
    (normalClosure.algHomEquiv ℚ K (AlgebraicClosure K)).symm
      (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))
  have : Normal ℚ (AlgebraicClosure K) :=
    { isAlgebraic := (Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)).isAlgebraic
      splits' := fun _ ↦ IsAlgClosed.splits _ }
  have : IsGalois ℚ N := ⟨⟩
  obtain ⟨ι₀⟩ : Nonempty (N →ₐ[ℚ] PadicAlgCl p) := ⟨IsAlgClosed.lift⟩
  obtain ⟨⟨P₁, hP₁prime, hP₁over⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 N) v.asIdeal
  have := hP₁prime
  -- the prime `P₁` of `𝓞 N` above `v` contains `p`, since `v` does
  have hP₁mem : (p : 𝓞 N) ∈ P₁ := by
    have h1 : (p : 𝓞 K) ∈ P₁.under (𝓞 K) := hP₁over.over ▸ hv
    have h2 := (Ideal.mem_under (𝓞 K) P₁).mp h1
    rwa [map_natCast] at h2
  obtain ⟨γ, hγ⟩ := AlgHom.exists_algEquiv_smul_padicPrime_asIdeal_eq p ι₀ hP₁mem
  refine ⟨ι₀.toRingHom.comp ((γ⁻¹).toRingHom.comp ιK.toRingHom), ?_⟩
  apply HeightOneSpectrum.ext
  ext x
  let xN : 𝓞 N := ⟨ιK (x : K), IsIntegral.map ιK x.property⟩
  have hxN : algebraMap (𝓞 K) (𝓞 N) x = xN := by
    apply Subtype.ext
    -- the coercion of an integral-closure element is the algebra map into `N`
    change algebraMap (𝓞 K) N x = ιK (x : K)
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K N, ← RingOfIntegers.coe_eq_algebraMap]
    -- compare the two elements of the normal closure in the algebraic closure:
    -- `ιK` is the inverse of `normalClosure.algHomEquiv` applied to the algebra map
    -- of `K`, so `apply_symm_apply` identifies its coercion with
    -- `algebraMap K _ (x : K)`, and the scalar tower identifies the other
    -- coercion with the same element
    have hι : ((ιK (x : K) : N) : AlgebraicClosure K)
        = algebraMap K (AlgebraicClosure K) (x : K) :=
      DFunLike.congr_fun ((normalClosure.algHomEquiv ℚ K
        (AlgebraicClosure K)).apply_symm_apply
        (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))) (x : K)
    have h1 : ((algebraMap K N (x : K) : N) : AlgebraicClosure K)
        = algebraMap K (AlgebraicClosure K) (x : K) := by
      have h := IsScalarTower.algebraMap_apply K N (AlgebraicClosure K) (x : K)
      rw [IntermediateField.algebraMap_apply] at h
      exact h.symm
    apply Subtype.ext
    exact h1.trans hι.symm
  have hσx : (ι₀.toRingHom.comp ((γ⁻¹).toRingHom.comp ιK.toRingHom)) (x : K)
      = ι₀.toRingHom ((γ⁻¹ • xN : 𝓞 N) : N) := by
    simp only [RingHom.comp_apply]
    rw [RingOfIntegers.coe_smul', AlgEquiv.smul_def]
    rfl
  -- membership in the induced prime is the norm condition, read at the Galois
  -- translate `γ⁻¹ • xN` of the transported integer
  rw [RingHom.mem_padicPrime_iff, hσx, ← RingHom.mem_padicPrime_iff (p := p),
    ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hγ]
  -- the transported integer is the image of `x`, and `P₁` contracts to `v`
  rw [← hxN, ← Ideal.mem_under, hP₁over.over]

namespace RingHom

/-- **Extension of an embedding to the completion.** The embedding `σ : K →+* PadicAlgCl p`
inducing `v` extends to a continuous ring homomorphism `K_v →+* PadicAlgCl p`, and an element
of `K_v` maps into `integerValuationSubring p` exactly when it is an integer of `K_v`. This
is the extension supplied by `RingHom.adicCompletionExtension`, transported along
`σ.padicPrime p = v`. -/
theorem exists_continuous_ringHom_adicCompletion_padicAlgCl (σ : K →+* PadicAlgCl p)
    (hσ : σ.padicPrime p = v) :
    ∃ e : v.adicCompletion K →+* PadicAlgCl p, Continuous e ∧
      (∀ x : K, e (algebraMap K (v.adicCompletion K) x) = σ x) ∧
      ∀ x : v.adicCompletion K, e x ∈ PadicAlgCl.integerValuationSubring p ↔
        x ∈ v.adicCompletionIntegers K := by
  rw [← hσ]
  refine ⟨σ.adicCompletionExtension p, σ.continuous_adicCompletionExtension p,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [HeightOneSpectrum.algebraMap_adicCompletion]
    exact σ.adicCompletionExtension_coe p x
  · rw [PadicAlgCl.mem_integerValuationSubring]
    exact σ.norm_adicCompletionExtension_le_one_iff p x

end RingHom

end Embedding

section Place

namespace ValuationSubring

variable {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
  {v : HeightOneSpectrum (𝓞 K)}

/-- The valuation of the rational prime `p` at a place of `Ω` pulled back from
`integerValuationSubring p` along an embedding `e` is less than `1`: the image of `p` is a
nonunit of `integerValuationSubring p`. In particular such a place can only lie over a
prime above `p`. -/
theorem valuation_comap_integerValuationSubring_natCast_lt_one {Ω : Type*} [Field Ω]
    (e : Ω →+* PadicAlgCl p) :
    ((PadicAlgCl.integerValuationSubring p).comap e).valuation (p : Ω) < 1 := by
  rw [← mem_nonunits_iff, mem_nonunits_comap,
    PadicAlgCl.mem_nonunits_integerValuationSubring, map_natCast]
  exact PadicAlgCl.norm_p_lt_one p

/-- **The pullback of `integerValuationSubring p` along an embedding is a place above the
induced prime.** If the restriction of `e : Ω →+* PadicAlgCl p` to `K` induces the prime
`v`, then the pullback of `integerValuationSubring p` along `e` lies over `v`. -/
theorem liesOver_comap_integerValuationSubring {Ω : Type*} [Field Ω] [Algebra K Ω]
    (e : Ω →+* PadicAlgCl p)
    (h : (e.comp (algebraMap K Ω)).padicPrime p = v) :
    ((PadicAlgCl.integerValuationSubring p).comap e).LiesOver v := by
  refine (ValuationSubring.liesOver_iff _).mpr fun x ↦ ?_
  rw [mem_nonunits_comap, PadicAlgCl.mem_nonunits_integerValuationSubring,
    IsScalarTower.algebraMap_apply (𝓞 K) K Ω x,
    ← RingOfIntegers.coe_eq_algebraMap, ← RingHom.comp_apply,
    ← RingHom.mem_padicPrime_iff (p := p), h]

omit [NumberField K] in
/-- The centre of a place `A` above `v`, on the integral closure of `𝓞 K` in `Ω`, lies over
`v`: its contraction to `𝓞 K` is `v`. -/
theorem LiesOver.under_centerIdeal_integralClosure {Ω : Type*} [Field Ω] [Algebra K Ω]
    {A : ValuationSubring Ω} (h : A.LiesOver v) :
    (A.valuation.centerIdeal (integralClosure (𝓞 K) Ω)
      (fun b ↦ A.valuation_algebraMap_integralClosure_le_one
        (⟨(b : Ω), isIntegral_trans _ b.property⟩ : integralClosure ℤ Ω))).under
        (𝓞 K) = v.asIdeal :=
  ((ValuationSubring.isCenteredAt_centerIdeal A _).under).unique h

/-- **Every place above `v` is a pullback of `integerValuationSubring p`.** For every place
`A` of the algebraic closure of `K` above a finite place `v` above `p`, there is an
embedding `e : AlgebraicClosure K →+* PadicAlgCl p` with `A` equal to the pullback of
`integerValuationSubring p` along `e`. -/
theorem LiesOver.exists_comap_integerValuationSubring_eq
    {A : ValuationSubring (AlgebraicClosure K)} (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (h : A.LiesOver v) :
    ∃ e : AlgebraicClosure K →+* PadicAlgCl p,
      (PadicAlgCl.integerValuationSubring p).comap e = A := by
  -- Take an embedding inducing `v`, extend it to `AlgebraicClosure K`, and move the pullback place
  -- onto `A` by the transitivity of the Galois action on the places above `v`.
  obtain ⟨σ, hσ⟩ := TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq p hv
  -- extend `σ` to the algebraic closure, using `σ` as the `K`-algebra structure
  let : Algebra K (PadicAlgCl p) := σ.toAlgebra
  obtain ⟨e₀⟩ : Nonempty (AlgebraicClosure K →ₐ[K] PadicAlgCl p) := ⟨IsAlgClosed.lift⟩
  have hcomp : e₀.toRingHom.comp (algebraMap K (AlgebraicClosure K)) = σ := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply]
    -- the ring-homomorphism coercion of `e₀` applies as the algebra homomorphism
    change e₀ (algebraMap K (AlgebraicClosure K) x) = σ x
    rw [AlgHom.commutes]
    exact DFunLike.congr_fun (RingHom.algebraMap_toAlgebra σ) x
  have hB : ((PadicAlgCl.integerValuationSubring p).comap e₀.toRingHom).LiesOver v :=
    liesOver_comap_integerValuationSubring p e₀.toRingHom (by rw [hcomp]; exact hσ)
  -- both places are centred at primes of the integral closure over `v`
  have hle : ∀ (B : ValuationSubring (AlgebraicClosure K))
      (b : integralClosure (𝓞 K) (AlgebraicClosure K)),
      B.valuation (algebraMap (integralClosure (𝓞 K) (AlgebraicClosure K))
        (AlgebraicClosure K) b) ≤ 1 :=
    fun B b ↦ (B.valuation_le_one_iff _).mpr
      (TauCeti.GaloisRep.algebraMap_mem_valuationSubring K B b)
  have hQQ' : (((PadicAlgCl.integerValuationSubring p).comap e₀.toRingHom).valuation.centerIdeal
        (integralClosure (𝓞 K) (AlgebraicClosure K)) (hle _)).under (𝓞 K)
      = (A.valuation.centerIdeal (integralClosure (𝓞 K) (AlgebraicClosure K))
        (hle _)).under (𝓞 K) :=
    hB.under_centerIdeal_integralClosure.trans h.under_centerIdeal_integralClosure.symm
  obtain ⟨τ, hτ⟩ := TauCeti.GaloisRep.exists_smul_eq_of_isCenteredAt
    (isCenteredAt_centerIdeal _ (hle _))
    (isCenteredAt_centerIdeal _ (hle _)) hQQ'
  -- the embedding is `e₀` precomposed with the inverse action of `τ`, as a ring
  -- homomorphism; the translate of a valuation subring is its pullback along that
  -- action (`ValuationSubring.pointwise_smul_eq_comap`), and pullbacks compose
  -- (`ValuationSubring.comap_comap`)
  refine ⟨e₀.toRingHom.comp
    (MulSemiringAction.toRingHom (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (AlgebraicClosure K) τ⁻¹), ?_⟩
  rw [hτ, ValuationSubring.pointwise_smul_eq_comap, ValuationSubring.comap_comap]

end ValuationSubring

end Place
