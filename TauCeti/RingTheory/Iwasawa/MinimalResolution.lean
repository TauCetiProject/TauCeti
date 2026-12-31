/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Regular
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.RingTheory.PowerSeries.Coinvariants
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.MinimalResolution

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
for general `O` one reduces modulo `ϖ` in place of `p`, and dimensions are taken over the residue
field of `O`, which is larger than `𝔽_p` when `O` has residue degree greater than one.

The ranks are computed by reducing the resolution twice. Reducing modulo `T`, the six-term
sequences of multiplication by `T` turn `0 → K → Λ^{d₀} → M → 0` (with `K` the image of `Λ^{d₁}`)
and `0 → Λ^{d₂} → Λ^{d₁} → K → 0` into exact sequences of `O`-modules
`0 → H₁ → K ⧸ TK → O^{d₀} → H₀ → 0` and `0 → O^{d₂} → O^{d₁} → K ⧸ TK → 0`. Minimality says that
all their maps into the free modules `O^{dᵢ}` land in `ϖ O^{dᵢ}`, and the six-term sequences of
multiplication by `ϖ` then read off `d₀`, `d₁` and `d₂`
(`TauCeti.Iwasawa.rank_eq_length_of_minimal_resolution`). The existence of a resolution of length
two holds over every regular local ring of dimension at most two
(`TauCeti.IsRegularLocalRing.exists_minimal_resolution`).

The resolution also gives the rank identity `rank_Λ(M) + rank_O(H₁) = rank_O(H₀)` of NSW (5.3.20)
(`TauCeti.Iwasawa.rank_add_rank_torsionBy_X_eq_rank_quotSMulTop_X`), the special case for Iwasawa
modules of `PowerSeries.rank_add_rank_torsionBy_X_eq_rank_quotSMulTop_X_of_exact`. For a torsion
module `M` it says that the invariants and the coinvariants have the same rank over `O`.

## Main results

* `TauCeti.Iwasawa.rank_eq_length_of_minimal_resolution`: the ranks of any minimal free
  resolution of length two are given by the formulas above.
* `TauCeti.Iwasawa.exists_minimal_resolution`: every finitely generated `Λ`-module has a minimal
  free resolution of length two with these ranks.
* `TauCeti.Iwasawa.rank_add_rank_torsionBy_X_eq_rank_quotSMulTop_X`: the rank identity
  `rank_Λ(M) + rank_O(H₁) = rank_O(H₀)`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, (5.3.19)–(5.3.20).
-/

public section

open Function IsLocalRing Submodule PowerSeries TauCeti

open scoped Pointwise

namespace TauCeti.Iwasawa

variable {O : Type*} [CommRing O]

section Reduction

/-- A nonzero scalar of a domain `O` is regular on the reduction `Λ^a ⧸ TΛ^a ≃ O^a`. -/
private theorem isSMulRegular_quotSMulTop_X_pi [IsDomain O] {ϖ : O} (hϖ : ϖ ≠ 0) (a : ℕ) :
    IsSMulRegular (QuotSMulTop (X : O⟦X⟧) (Fin a → O⟦X⟧)) ϖ :=
  ((quotSMulTopXPiEquiv O (Fin a)).isSMulRegular_congr ϖ).mpr (.of_ne_zero hϖ)

/-- If `(ϖ)` is a maximal ideal of `O`, the reduction of `Λ^a` modulo `(ϖ, T)` has length `a`
over `O`. -/
private theorem length_quotSMulTop_quotSMulTop_X_pi {ϖ : O} (hϖ : (Ideal.span {ϖ}).IsMaximal)
    (a : ℕ) : Module.length O (QuotSMulTop ϖ (QuotSMulTop (X : O⟦X⟧) (Fin a → O⟦X⟧))) = a := by
  rw [(QuotSMulTop.congr ϖ (quotSMulTopXPiEquiv O (Fin a))).length_eq]
  dsimp only [QuotSMulTop]
  rw [← ideal_span_singleton_smul, Ideal.length_pi_quotient_smul_top_eq_card_mul,
    Ideal.length_quotient_eq_one, mul_one, Fintype.card_fin]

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

/-- If `ϖ` generates the maximal ideal of the local ring `O`, a `Λ`-linear map into `Λ^a` whose
values have entries in the maximal ideal `(ϖ, T)` reduces modulo `T` to a map into
`ϖ (Λ^a ⧸ TΛ^a)`. -/
private theorem range_quotSMulTop_map_le_smul_top [IsLocalRing O] {ϖ : O}
    (hϖ : maximalIdeal O = Ideal.span {ϖ}) {a : ℕ} {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N]
    [Module O N] [IsScalarTower O O⟦X⟧ N] {d : N →ₗ[O⟦X⟧] (Fin a → O⟦X⟧)}
    (hd : ∀ v i, d v i ∈ maximalIdeal O⟦X⟧) :
    LinearMap.range ((QuotSMulTop.map (X : O⟦X⟧) d).restrictScalars O) ≤ ϖ • ⊤ := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.restrictScalars_apply, QuotSMulTop.map_apply_mk]
  exact mk_mem_smul_top_of_forall_mem_maximalIdeal hϖ (hd v)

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
  -- Reduce `0 → K → Λ^{a₀} → M → 0` and `0 → Λ^{a₂} → Λ^{a₁} → K → 0` modulo `T`, over `O`.
  set K := LinearMap.range d₁₀
  have hKε : Exact K.subtype ε := h₁₀.range_subtype
  have hd₁₀ := d₁₀.surjective_rangeRestrict
  have hreg : IsSMulRegular (Fin a₀ → O⟦X⟧) (X : O⟦X⟧) := .of_ne_zero X_ne_zero
  have hmax : (Ideal.span {ϖ}).IsMaximal := hϖ.maximalIdeal_eq ▸ maximalIdeal.isMaximal O
  -- By minimality, all maps into the reductions `O^{aᵢ}` of the free modules land in `ϖ O^{aᵢ}`.
  have hα := range_quotSMulTop_map_le_smul_top hϖ.maximalIdeal_eq hm₂₁
  have hj := range_quotSMulTop_map_le_smul_top (d := K.subtype) hϖ.maximalIdeal_eq
    fun ⟨_, v, hv⟩ ↦ by simpa only [Submodule.subtype_apply, ← hv] using hm₁₀ v
  have key := length_quotSMulTop_eq_of_range_le_smul_top
    (β := (QuotSMulTop.map (X : O⟦X⟧) d₁₀.rangeRestrict).restrictScalars O)
    (π := (QuotSMulTop.map (X : O⟦X⟧) ε).restrictScalars O)
    (δ := (torsionByδ (X : O⟦X⟧) hKε K.injective_subtype hε).restrictScalars O)
    (by simpa only [LinearMap.coe_restrictScalars] using
      injective_quotSMulTop_map_of_isSMulRegular h₂₁.rangeRestrict hd₂₁ (hreg.submodule K _))
    (by simpa only [LinearMap.coe_restrictScalars] using
      QuotSMulTop.map_exact X h₂₁.rangeRestrict hd₁₀)
    (by simpa only [LinearMap.coe_restrictScalars] using QuotSMulTop.map_surjective X hd₁₀)
    (isSMulRegular_quotSMulTop_X_pi hϖ.ne_zero a₁) hα
    (by simpa only [LinearMap.coe_restrictScalars] using
      injective_torsionByδ hKε K.injective_subtype hε hreg)
    (by simpa only [LinearMap.coe_restrictScalars] using
      exact_torsionByδ_quotSMulTop_map hKε K.injective_subtype hε)
    (by simpa only [LinearMap.coe_restrictScalars] using QuotSMulTop.map_exact X hKε hε)
    (by simpa only [LinearMap.coe_restrictScalars] using QuotSMulTop.map_surjective X hε)
    (isSMulRegular_quotSMulTop_X_pi hϖ.ne_zero a₀) hj
  simpa only [length_quotSMulTop_quotSMulTop_X_pi hmax] using key

end Ranks

section Existence

variable [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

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
  obtain ⟨a₀, a₁, a₂, d₂₁, d₁₀, ε, h⟩ := TauCeti.IsRegularLocalRing.exists_minimal_resolution
    (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O)).le M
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

/-- **The rank identity for Iwasawa modules** (NSW (5.3.20)). Let `O` be a discrete valuation ring
and `M` a finitely generated `Λ = O⟦T⟧`-module, with coinvariants `H₀ = M ⧸ TM` and invariants
`H₁ = M[T]`. Then `rank_Λ(M) + rank_O(H₁) = rank_O(H₀)`. -/
theorem rank_add_rank_torsionBy_X_eq_rank_quotSMulTop_X (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] [Module O M] [IsScalarTower O O⟦X⟧ M] :
    Module.rank O⟦X⟧ M + Module.rank O (torsionBy O⟦X⟧ M X) =
      Module.rank O (QuotSMulTop (X : O⟦X⟧) M) := by
  obtain ⟨_, _, _, _, _, _, hd₂₁, h₂₁, h₁₀, hε, -⟩ :=
    TauCeti.IsRegularLocalRing.exists_minimal_resolution
      (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O)).le M
  exact PowerSeries.rank_add_rank_torsionBy_X_eq_rank_quotSMulTop_X_of_exact hd₂₁ h₂₁ h₁₀ hε

end Existence

end TauCeti.Iwasawa
