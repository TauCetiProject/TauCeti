/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Regular
public import TauCeti.RingTheory.LocalRing.Module
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.RingTheory.Regular.Kernel
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo

/-!
# The minimal resolution of an Iwasawa module

Let `O` be a discrete valuation ring with uniformizer `ϖ`, let `Λ = O⟦T⟧`, and let `M` be a
finitely generated `Λ`-module. Write `H₀ = M ⧸ TM` for its coinvariants and `H₁ = M[T]` for its
invariants; both are finitely generated `O`-modules. Since `Λ` is regular local of dimension two,
with regular system of parameters `ϖ, T`, the module `M` has a minimal free resolution

`0 → Λ^{d₂} → Λ^{d₁} → Λ^{d₀} → M → 0`,

with differentials whose entries lie in the maximal ideal `(ϖ, T)`, and its ranks are

* `d₀ = ℓ_O(H₀ ⧸ ϖH₀)`,
* `d₁ = ℓ_O(H₀[ϖ]) + ℓ_O(H₁ ⧸ ϖH₁)`,
* `d₂ = ℓ_O(H₁[ϖ])`,

where `ℓ_O` is the length over `O`, which is the dimension over the residue field for these
`ϖ`-torsion modules. Over `O = ℤ_p` these are the `𝔽_p`-dimensions of Neukirch–Schmidt–Wingberg;
over a ramified or unramified `O ≠ ℤ_p` the residue field of `O` must be used, not `𝔽_p`.

The ranks are computed by reducing the resolution twice. Reducing modulo `T`, the six-term
sequences of multiplication by `T` turn `0 → K → Λ^{d₀} → M → 0` (with `K` the image of `Λ^{d₁}`)
and `0 → Λ^{d₂} → Λ^{d₁} → K → 0` into exact sequences of `O`-modules
`0 → H₁ → K ⧸ TK → O^{d₀} → H₀ → 0` and `0 → O^{d₂} → O^{d₁} → K ⧸ TK → 0`. Minimality says that
all their maps into the free modules `O^{dᵢ}` land in `ϖ O^{dᵢ}`, and the six-term sequences of
multiplication by `ϖ` then read off `d₀`, `d₁` and `d₂`
(`TauCeti.Iwasawa.rank_eq_length_of_minimal_resolution`). The existence of a resolution of length
two is the depth lemma: the kernel of a map between free `Λ`-modules is free, because `ϖ, T` stays
weakly regular on it.

## Main results

* `TauCeti.Iwasawa.rank_eq_length_of_minimal_resolution`: the ranks of any minimal free
  resolution of length two are given by the formulas above.
* `TauCeti.Iwasawa.exists_minimal_resolution`: every finitely generated `Λ`-module has a minimal
  free resolution of length two with these ranks.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, (5.3.19)–(5.3.20).
-/

public section

open Function IsLocalRing Submodule PowerSeries TauCeti RingTheory.Sequence

open scoped Pointwise

namespace TauCeti.Iwasawa

variable {O : Type*} [CommRing O]

section Reduction

/-- An element of `Λ^a` lies in `T Λ^a` exactly when all its constant coefficients vanish. -/
private theorem mem_X_smul_top_pi_iff {a : ℕ} {v : Fin a → O⟦X⟧} :
    v ∈ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ (Fin a → O⟦X⟧)) ↔ ∀ i, constantCoeff (v i) = 0 := by
  rw [mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, -, rfl⟩ i
    simp
  · intro h
    choose w hw using fun i ↦ X_dvd_iff.mpr (h i)
    exact ⟨w, trivial, funext fun i ↦ (hw i).symm⟩

/-- The reduction `Λ^a ⧸ TΛ^a` of a free `Λ`-module is `O^a`, by the constant coefficients. -/
private theorem nonempty_quotSMulTop_X_pi_equiv (a : ℕ) :
    Nonempty (QuotSMulTop (X : O⟦X⟧) (Fin a → O⟦X⟧) ≃ₗ[O] (Fin a → O)) := by
  let φ : (Fin a → O⟦X⟧) →ₗ[O] (Fin a → O) := LinearMap.pi fun i ↦ coeff 0 ∘ₗ LinearMap.proj i
  have hφ : Surjective φ := fun v ↦ ⟨fun i ↦ C (v i), funext fun i ↦ by simp [φ]⟩
  have hker : LinearMap.ker φ =
      ((X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ (Fin a → O⟦X⟧))).restrictScalars O := by
    ext v
    simp [φ, mem_X_smul_top_pi_iff, funext_iff]
  exact ⟨(Submodule.Quotient.restrictScalarsEquiv O _).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ φ.quotKerEquivOfSurjective hφ⟩

/-- A nonzero scalar of a domain `O` is regular on the reduction `Λ^a ⧸ TΛ^a ≃ O^a`. -/
private theorem isSMulRegular_quotSMulTop_X_pi [IsDomain O] {ϖ : O} (hϖ : ϖ ≠ 0) (a : ℕ) :
    IsSMulRegular (QuotSMulTop (X : O⟦X⟧) (Fin a → O⟦X⟧)) ϖ :=
  ((nonempty_quotSMulTop_X_pi_equiv a).some.isSMulRegular_congr ϖ).mpr (.of_ne_zero hϖ)

/-- If `(ϖ)` is a maximal ideal of `O`, the reduction of `Λ^a` modulo `(ϖ, T)` has length `a`
over `O`. -/
private theorem length_quotSMulTop_quotSMulTop_X_pi {ϖ : O} (hϖ : (Ideal.span {ϖ}).IsMaximal)
    (a : ℕ) : Module.length O (QuotSMulTop ϖ (QuotSMulTop (X : O⟦X⟧) (Fin a → O⟦X⟧))) = a := by
  rw [(QuotSMulTop.congr ϖ (nonempty_quotSMulTop_X_pi_equiv a).some).length_eq]
  dsimp only [QuotSMulTop]
  rw [← ideal_span_singleton_smul, length_pi_quotient_smul_top]
  have : Module.length O (O ⧸ Ideal.span {ϖ} • (⊤ : Submodule O O)) = 1 := by
    rw [Module.length_eq_one_iff, smul_eq_mul, Ideal.mul_top, isSimpleModule_iff_isCoatom]
    exact Ideal.isMaximal_def.mp hϖ
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- If `ϖ` generates the maximal ideal of the local ring `O`, an element of `Λ^a` with entries in
the maximal ideal `(ϖ, T)` reduces modulo `T` into `ϖ (Λ^a ⧸ TΛ^a)`. -/
private theorem mk_mem_smul_top_of_forall_mem_maximalIdeal [IsLocalRing O] {ϖ : O}
    (hϖ : maximalIdeal O = Ideal.span {ϖ}) {a : ℕ} {v : Fin a → O⟦X⟧}
    (hv : ∀ i, v i ∈ maximalIdeal O⟦X⟧) :
    (Submodule.Quotient.mk v : QuotSMulTop (X : O⟦X⟧) (Fin a → O⟦X⟧)) ∈
      ϖ • (⊤ : Submodule O (QuotSMulTop (X : O⟦X⟧) (Fin a → O⟦X⟧))) := by
  simp_rw [TauCeti.PowerSeries.maximalIdeal_eq_span_insert_X hϖ.symm, Set.image_singleton,
    Ideal.mem_span_pair] at hv
  choose q p hpq using hv
  refine (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨Submodule.Quotient.mk p, trivial, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_X_smul_top_pi_iff]
  intro i
  simp [← hpq i, smul_eq_C_mul, mul_comm]

end Reduction

section Ranks

variable [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {M : Type*} [AddCommGroup M]
  [Module O⟦X⟧ M] [Module O M] [IsScalarTower O O⟦X⟧ M]

/-- **The ranks of a minimal resolution.** Let `0 → Λ^{a₂} → Λ^{a₁} → Λ^{a₀} → M → 0` be an exact
sequence of `Λ = O⟦T⟧`-modules whose differentials `Λ^{a₂} → Λ^{a₁}` and `Λ^{a₁} → Λ^{a₀}` have
entries in the maximal ideal. With `H₀ = M ⧸ TM` and `H₁ = M[T]`, its ranks are
`a₀ = ℓ_O(H₀ ⧸ ϖH₀)`, `a₁ = ℓ_O(H₀[ϖ]) + ℓ_O(H₁ ⧸ ϖH₁)` and `a₂ = ℓ_O(H₁[ϖ])` (NSW (5.3.20)). -/
theorem rank_eq_length_of_minimal_resolution (hϖ : Irreducible ϖ) {a₀ a₁ a₂ : ℕ}
    {d₂₁ : (Fin a₂ → O⟦X⟧) →ₗ[O⟦X⟧] (Fin a₁ → O⟦X⟧)}
    {d₁₀ : (Fin a₁ → O⟦X⟧) →ₗ[O⟦X⟧] (Fin a₀ → O⟦X⟧)} {ε : (Fin a₀ → O⟦X⟧) →ₗ[O⟦X⟧] M}
    (hd₂₁ : Injective d₂₁) (h₂₁ : Exact d₂₁ d₁₀) (h₁₀ : Exact d₁₀ ε) (hε : Surjective ε)
    (hm₂₁ : ∀ v i, d₂₁ v i ∈ maximalIdeal O⟦X⟧) (hm₁₀ : ∀ v i, d₁₀ v i ∈ maximalIdeal O⟦X⟧) :
    (a₀ : ℕ∞) = Module.length O (QuotSMulTop ϖ (QuotSMulTop (X : O⟦X⟧) M)) ∧
      (a₁ : ℕ∞) = Module.length O (torsionBy O (QuotSMulTop (X : O⟦X⟧) M) ϖ) +
        Module.length O (QuotSMulTop ϖ (torsionBy O⟦X⟧ M X)) ∧
      (a₂ : ℕ∞) = Module.length O (torsionBy O (torsionBy O⟦X⟧ M X) ϖ) := by
  -- Reduce `0 → K → Λ^{a₀} → M → 0` and `0 → Λ^{a₂} → Λ^{a₁} → K → 0` modulo `T`.
  set K := LinearMap.range d₁₀
  have hKε : Exact K.subtype ε := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, h₁₀.linearMap_ker_eq]
  have hreg (a : ℕ) : IsSMulRegular (Fin a → O⟦X⟧) (X : O⟦X⟧) := .of_ne_zero X_ne_zero
  have hδinj := injective_torsionByδ hKε K.injective_subtype hε (hreg a₀)
  have hδex := exact_torsionByδ_quotSMulTop_map (r := (X : O⟦X⟧)) hKε K.injective_subtype hε
  have hπex := QuotSMulTop.map_exact (X : O⟦X⟧) hKε hε
  have hπsurj := QuotSMulTop.map_surjective (X : O⟦X⟧) hε
  have h₂₁' := h₂₁.rangeRestrict
  have hαinj := injective_quotSMulTop_map_of_isSMulRegular h₂₁' hd₂₁ ((hreg a₀).submodule K _)
  have hαβ := QuotSMulTop.map_exact (X : O⟦X⟧) h₂₁' d₁₀.surjective_rangeRestrict
  have hβsurj := QuotSMulTop.map_surjective (X : O⟦X⟧) d₁₀.surjective_rangeRestrict
  -- Over `O`, all maps into the reductions `O^{aᵢ}` of the free modules land in `ϖ O^{aᵢ}`.
  set α := (QuotSMulTop.map (X : O⟦X⟧) d₂₁).restrictScalars O
  set β := (QuotSMulTop.map (X : O⟦X⟧) d₁₀.rangeRestrict).restrictScalars O
  set π := (QuotSMulTop.map (X : O⟦X⟧) ε).restrictScalars O
  set j := (QuotSMulTop.map (X : O⟦X⟧) K.subtype).restrictScalars O
  have hαβ' : Exact α β := hαβ
  have hjπ : Exact j π := hπex
  have hα : LinearMap.range α ≤ ϖ • ⊤ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact mk_mem_smul_top_of_forall_mem_maximalIdeal hϖ.maximalIdeal_eq (hm₂₁ v)
  have hj : LinearMap.range j ≤ ϖ • ⊤ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨⟨_, v, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact mk_mem_smul_top_of_forall_mem_maximalIdeal hϖ.maximalIdeal_eq (hm₁₀ v)
  -- `0 → O^{a₂} → O^{a₁} → K ⧸ TK → 0` gives `a₂ = ℓ((K ⧸ TK)[ϖ])` and `a₁ = ℓ(K ⧸ TK ⧸ ϖ)`.
  have hN₂ := (LinearEquiv.ofBijective _ (bijective_torsionByδ_of_range_le_smul_top hαβ' hαinj
    hβsurj (isSMulRegular_quotSMulTop_X_pi hϖ.ne_zero a₁) hα)).length_eq
  have hN₁ := (LinearEquiv.ofBijective _
    (bijective_quotSMulTop_map_of_range_le_smul_top hαβ' hβsurj hα)).length_eq
  -- `K ⧸ TK → O^{a₀} → H₀ → 0` gives `a₀ = ℓ(H₀ ⧸ ϖH₀)` and computes `K ⧸ TK` from `ker j`.
  have hP₀ := isSMulRegular_quotSMulTop_X_pi hϖ.ne_zero a₀
  have hH₀ := (LinearEquiv.ofBijective _
    (bijective_quotSMulTop_map_of_range_le_smul_top hjπ hπsurj hj)).length_eq
  have hKq := length_quotSMulTop_eq_add_of_range_le_smul_top hjπ hπsurj hP₀ hj
  have hKt := LinearEquiv.length_eq (M := torsionBy O (LinearMap.ker j) ϖ)
    (LinearEquiv.ofBijective _ (bijective_torsionByMap_subtype_ker hP₀))
  -- The connecting map of `0 → K → Λ^{a₀} → M → 0` identifies `H₁ = M[T]` with `ker j`.
  set δ := (torsionByδ (X : O⟦X⟧) hKε K.injective_subtype hε).restrictScalars O
  have hδrange : LinearMap.range δ = LinearMap.ker j :=
    SetLike.ext fun x ↦ (hδex x).symm
  let e := (LinearEquiv.ofInjective δ hδinj).trans (LinearEquiv.ofEq _ _ hδrange)
  have hH₁t : Module.length O (torsionBy O (torsionBy O⟦X⟧ M X) ϖ) =
      Module.length O (torsionBy O (LinearMap.ker j) ϖ) :=
    le_antisymm (Module.length_le_of_injective _ (injective_torsionByMap e.injective))
      (Module.length_le_of_injective _ (injective_torsionByMap e.symm.injective))
  have hmax : (Ideal.span {ϖ}).IsMaximal := hϖ.maximalIdeal_eq ▸ maximalIdeal.isMaximal O
  rw [length_quotSMulTop_quotSMulTop_X_pi hmax] at hN₁ hN₂ hH₀
  refine ⟨hH₀, ?_, ?_⟩
  · rw [hN₁, hKq, (QuotSMulTop.congr ϖ e).length_eq, add_comm]
  · rw [← hN₂, hH₁t, hKt]

end Ranks

section Existence

/-- An element of `Λ^a` lying in `𝔪 Λ^a` has all its entries in the maximal ideal `𝔪`. -/
private theorem apply_mem_maximalIdeal_of_mem_smul_top [IsLocalRing O] {a : ℕ} {v : Fin a → O⟦X⟧}
    (hv : v ∈ maximalIdeal O⟦X⟧ • (⊤ : Submodule O⟦X⟧ (Fin a → O⟦X⟧))) (i : Fin a) :
    v i ∈ maximalIdeal O⟦X⟧ := by
  simpa [smul_eq_mul, Ideal.mul_top] using (Ideal.mem_smul_top_pi_iff _).mp hv i

variable [IsDomain O] [IsDiscreteValuationRing O]

/-- Every finitely generated `Λ`-module has a minimal free resolution of length two: covering `M`
and then the first syzygy minimally, the second syzygy is free by the depth lemma. -/
private theorem exists_minimal_resolution_aux (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] :
    ∃ (a₀ a₁ a₂ : ℕ) (d₂₁ : (Fin a₂ → O⟦X⟧) →ₗ[O⟦X⟧] (Fin a₁ → O⟦X⟧))
      (d₁₀ : (Fin a₁ → O⟦X⟧) →ₗ[O⟦X⟧] (Fin a₀ → O⟦X⟧)) (ε : (Fin a₀ → O⟦X⟧) →ₗ[O⟦X⟧] M),
      Injective d₂₁ ∧ Exact d₂₁ d₁₀ ∧ Exact d₁₀ ε ∧ Surjective ε ∧
        (∀ v i, d₂₁ v i ∈ maximalIdeal O⟦X⟧) ∧ (∀ v i, d₁₀ v i ∈ maximalIdeal O⟦X⟧) := by
  obtain ⟨ε, hε, hεker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul O⟦X⟧ M
  obtain ⟨φ, hφ, hφker⟩ :=
    TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul O⟦X⟧ (LinearMap.ker ε)
  set d₁₀ := (LinearMap.ker ε).subtype ∘ₗ φ
  have hker : LinearMap.ker d₁₀ = LinearMap.ker φ := by
    rw [LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot]
  -- The second syzygy is free: `ϖ, T` is weakly regular on `Λ^{a₁}`, hence on `ker d₁₀`.
  have : Module.Free O⟦X⟧ (LinearMap.ker d₁₀) := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hspan := TauCeti.PowerSeries.maximalIdeal_eq_span_C_X hϖ
    have hΛ := (TauCeti.IsRegularLocalRing.isRegular_of_span_pair_eq_maximalIdeal
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing hspan.symm).toIsWeaklyRegular
    refine TauCeti.IsRegularLocalRing.free_of_isWeaklyRegular hspan.symm (.ker d₁₀ ?_
      (.of_ne_zero ((map_ne_zero_iff _ (C_injective)).mpr hϖ.ne_zero)))
    exact ((TensorProduct.rid O⟦X⟧ _).isWeaklyRegular_congr _).mp hΛ.isWeaklyRegular_lTensor
  let b := Module.finBasis O⟦X⟧ (LinearMap.ker d₁₀)
  refine ⟨_, _, _, (LinearMap.ker d₁₀).subtype ∘ₗ b.equivFun.symm.toLinearMap, d₁₀, ε,
    (LinearMap.ker d₁₀).injective_subtype.comp b.equivFun.symm.injective, ?_, ?_, hε,
    fun v i ↦ ?_, fun v i ↦ ?_⟩
  · rw [LinearMap.exact_iff, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      Submodule.range_subtype]
  · rw [LinearMap.exact_iff, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hφ),
      Submodule.range_subtype]
  · refine apply_mem_maximalIdeal_of_mem_smul_top (hφker ?_) i
    rw [← hker]
    exact Submodule.coe_mem _
  · exact apply_mem_maximalIdeal_of_mem_smul_top (hεker (φ v).property) i

variable {ϖ : O}

/-- **The minimal resolution of an Iwasawa module** (NSW (5.3.19)–(5.3.20)). Let `O` be a
discrete valuation ring with uniformizer `ϖ` and `M` a finitely generated `Λ = O⟦T⟧`-module, with
coinvariants `H₀ = M ⧸ TM` and invariants `H₁ = M[T]`. Then `M` has a free resolution
`0 → Λ^{d₂} → Λ^{d₁} → Λ^{d₀} → M → 0` whose two inner differentials have entries in the maximal
ideal, with `d₀ = ℓ_O(H₀ ⧸ ϖH₀)`, `d₁ = ℓ_O(H₀[ϖ]) + ℓ_O(H₁ ⧸ ϖH₁)` and `d₂ = ℓ_O(H₁[ϖ])`. -/
theorem exists_minimal_resolution (hϖ : Irreducible ϖ) (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] [Module O M] [IsScalarTower O O⟦X⟧ M] :
    let H₀ := QuotSMulTop (X : O⟦X⟧) M
    let H₁ := torsionBy O⟦X⟧ M X
    let d₀ := (Module.length O (QuotSMulTop ϖ H₀)).toNat
    let d₁ := (Module.length O (torsionBy O H₀ ϖ)).toNat +
      (Module.length O (QuotSMulTop ϖ H₁)).toNat
    let d₂ := (Module.length O (torsionBy O H₁ ϖ)).toNat
    ∃ (d₂₁ : (Fin d₂ → O⟦X⟧) →ₗ[O⟦X⟧] (Fin d₁ → O⟦X⟧))
      (d₁₀ : (Fin d₁ → O⟦X⟧) →ₗ[O⟦X⟧] (Fin d₀ → O⟦X⟧)) (ε : (Fin d₀ → O⟦X⟧) →ₗ[O⟦X⟧] M),
      Injective d₂₁ ∧ Exact d₂₁ d₁₀ ∧ Exact d₁₀ ε ∧ Surjective ε ∧
        (∀ v i, d₂₁ v i ∈ maximalIdeal O⟦X⟧) ∧ (∀ v i, d₁₀ v i ∈ maximalIdeal O⟦X⟧) := by
  intro H₀ H₁ d₀ d₁ d₂
  obtain ⟨a₀, a₁, a₂, d₂₁, d₁₀, ε, h⟩ := exists_minimal_resolution_aux (O := O) M
  obtain ⟨e₀, e₁, e₂⟩ := rank_eq_length_of_minimal_resolution hϖ h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2
  have h₀ : a₀ = d₀ := by simp [d₀, H₀, ← e₀]
  have h₂ : a₂ = d₂ := by simp [d₂, H₁, ← e₂]
  have h₁ : a₁ = d₁ := by
    have hne : (a₁ : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top a₁
    rw [e₁] at hne
    obtain ⟨hne₁, hne₂⟩ := WithTop.add_ne_top.mp hne
    rw [← ENat.toNat_natCast a₁, e₁, ENat.toNat_add hne₁ hne₂]
  subst h₀ h₁ h₂
  exact ⟨d₂₁, d₁₀, ε, h⟩

end Existence

end TauCeti.Iwasawa
