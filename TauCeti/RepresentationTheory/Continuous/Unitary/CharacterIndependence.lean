/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Integrated.HilbertSchmidt
public import TauCeti.RepresentationTheory.Continuous.Unitary.Dual
public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.HilbertSum
import TauCeti.RepresentationTheory.Continuous.Unitary.VonNeumann

/-!
# Independence of characters of irreducible unitary representations

Let `(πᵢ)` be a family of irreducible unitary representations of a locally compact group `G`, and
suppose that every operator `πᵢ(f)`, for `f ∈ C_c(G)`, is Hilbert–Schmidt. This file proves that the
functions `f ↦ ‖πᵢ(f)‖_HS²` are linearly independent, also for infinite linear combinations: if the
`πᵢ` are pairwise inequivalent and `∑ᵢ cᵢ ‖πᵢ(f)‖_HS² = 0`, with a convergent series, for every `f`,
then every `cᵢ` vanishes. With repetitions the coefficients of each equivalence class add up to
zero.

If the Haar measure is inversion invariant, that is, if `G` is unimodular, then `‖πᵢ(f)‖_HS²` is the
value `tr πᵢ(f^* ⋆ f)` of the character of `πᵢ` at `f^* ⋆ f`
(`ContRepresentation.IsUnitary.trace_integratedOperatorCc_of_mconvolution`), so this is independence
of characters. The results below do not need unimodularity.

Two families of such representations with `∑ᵢ ‖πᵢ(f)‖_HS² = ∑ⱼ ‖ρⱼ(f)‖_HS²` for every `f` thus
contain the same representations with the same multiplicities. This is the step by which an
equality of traces on two spaces of automorphic forms gives a correspondence of their irreducible
constituents.

## Main results

* `ContRepresentation.eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm`: the general statement. The
  operators `πᵢ(f)` are replaced by Hilbert–Schmidt operators `Φᵢ(a)` depending linearly on a
  parameter `a` in any complex vector space whose parameters can be translated by `G`. This covers
  spaces of test functions other than `C_c(G)`, for instance functions transforming by a character
  of the centre.
* `ContRepresentation.eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_of_submodule`: independence of
  characters for coefficients that depend only on the equivalence class, tested on a subspace `𝓕` of
  `C_c(G)`.
* `ContRepresentation.eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_integratedOperatorCc`: the case
  `𝓕 = C_c(G)`, for a locally compact group.
* `ContRepresentation.eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_rep`: the same for coefficients
  that are a function on the unitary dual.
* `ContRepresentation.hasSum_unitarilyEquivalent_zero`: for arbitrary coefficients, the sum over
  each equivalence class converges and vanishes.
* `ContRepresentation.exists_equiv_unitarilyEquivalent_of_hasSum_sq_hilbertSchmidtNorm`: families
  with the same character are equivalent member by member along a bijection of the index types.
* `ContRepresentation.unitarilyEquivalent_hilbertSum_of_hasSum_sq_hilbertSchmidtNorm`: their
  Hilbert direct sums are unitarily equivalent.

Except for the case `𝓕 = C_c(G)`, the results on `C_c(G)` need the series only for functions `f` in
a subspace `𝓕`, for example the smooth ones or the span of the factorizable ones. Two conditions on
`𝓕` are assumed: it is stable under left translation, and every member with a nonzero coefficient
has `πᵢ(f) ≠ 0` for some `f ∈ 𝓕`. The second holds for `𝓕 = C_c(G)` if `G` is locally compact, by
`ContRepresentation.exists_integratedOperatorCc_apply_ne_zero`.

## Proof

Choose Hilbert bases of the sources, and send a parameter `a` to the family of all columns
`‖cᵢ‖ ^ (1 / 2) • Φᵢ(a) bᵢₖ`. It is a vector of the Hilbert direct sum `K` of the representations
`πᵢ`, each repeated once for every `k`. The closure `M` of the space of these vectors is an
invariant subspace. Let `D` be the diagonal operator on `K` given by the phases `cᵢ / ‖cᵢ‖`. By
Schur's lemma it preserves `M`
(`ContRepresentation.mapCLM_smul_one_mem_adjoin_range_hilbertSum`). The hypothesis says that
`⟪v, D v⟫ = 0` for the vectors `v` above, hence for all `v ∈ M`, so `D` vanishes on `M` by
polarization. This means that `Φᵢ(a) = 0` whenever `cᵢ ≠ 0`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16, where independence of characters is used to compare traces on `GL(2)` and
  on a quaternion algebra.
-/

public section

open MeasureTheory TauCeti TauCeti.OperatorIdealFamily TauCeti.UnitaryDual
open scoped CompactlySupported InnerProductSpace

namespace ContRepresentation

section Abstract

variable {G ι A : Type*} [Group G] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {π : ∀ i, ContRepresentation ℂ G (H i)} [AddCommGroup A] [Module ℂ A]

/-- **Vector form of independence.** Let `Ψ a i`, for `a` in a complex vector space, be a vector of
the irreducible unitary representation `π i` that is linear in `a`, and suppose that `G` acts on the
parameters `a`. If the coefficients `c i` are constant on equivalence classes and
`∑ᵢ c i ‖Ψ a i‖² = 0` for every `a`, then `Ψ a i = 0` whenever `c i ≠ 0`. -/
private theorem smul_apply_eq_zero_of_hasSum
    (hπ : ∀ i, (π i).IsUnitary) (hirr : ∀ i, (π i).IsTopologicallyIrreducible) {c : ι → ℂ}
    (hc : ∀ i j, (π i).UnitarilyEquivalent (π j) → c i = c j)
    (Ψ : A →ₗ[ℂ] ∀ i, H i) (hΨ : ∀ g a, ∃ a', ∀ i, Ψ a' i = π i g (Ψ a i))
    (h0 : ∀ a, HasSum (fun i ↦ c i * (‖Ψ a i‖ : ℂ) ^ 2) 0) (a : A) (i : ι) :
    c i • Ψ a i = 0 := by
  -- Scale the coordinates by `‖c i‖ ^ (1 / 2)`, so that `Ψ a` becomes a vector of the direct sum.
  have hx (a : A) (i : ι) : ‖(√‖c i‖ : ℂ) • Ψ a i‖ ^ 2 = ‖c i * (‖Ψ a i‖ : ℂ) ^ 2‖ := by
    simp [norm_smul, mul_pow, abs_of_nonneg, Real.sq_sqrt]
  let Ψ' : A →ₗ[ℂ] lp H 2 :=
    { toFun a := ⟨fun i ↦ (√‖c i‖ : ℂ) • Ψ a i, memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, hx] using (h0 a).summable.norm)⟩
      map_add' a a' := by ext i; simp
      map_smul' z a := by ext i; simp [smul_comm z] }
  have hΨ' (a : A) (i : ι) : Ψ' a i = (√‖c i‖ : ℂ) • Ψ a i := by simp [Ψ']
  -- The diagonal operator given by the phases of the coefficients.
  have hd (i : ι) : ‖(c i / ‖c i‖) • (1 : H i →L[ℂ] H i)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [norm_smul] using mul_le_mul_of_nonneg_right (div_self_le_one ‖c i‖) (norm_nonneg v)
  have hdc (i : ι) : c i / ‖c i‖ * ‖c i‖ = c i := by
    by_cases h : c i = 0
    · simp [h]
    · exact div_mul_cancel₀ _ (by simpa using h)
  have hzero := (isUnitary_hilbertSum π hπ).apply_eq_zero_of_forall_inner_apply_eq_zero
    (mapCLM_smul_one_mem_adjoin_range_hilbertSum hπ hirr (d := fun i ↦ c i / ‖c i‖)
      (fun i j h ↦ by rw [hc i j h]) zero_le_one hd) (W := LinearMap.range Ψ') ?_ ?_ ⟨a, rfl⟩
  · by_cases hi : c i = 0
    · simp [hi]
    · simpa [hΨ', hi] using congr($hzero i)
  · rintro g _ ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := hΨ g a
    exact ⟨a', by ext i; simp [hΨ', ha']⟩
  · rintro _ ⟨a, rfl⟩
    refine (lp.hasSum_inner (𝕜 := ℂ) (Ψ' a) _).unique ((h0 a).congr_fun fun i ↦ ?_)
    have hsq : (‖Ψ' a i‖ : ℂ) ^ 2 = ‖c i‖ * (‖Ψ a i‖ : ℂ) ^ 2 := by
      rw [hΨ', ← Complex.ofReal_pow, hx]
      simp
    simp only [lp.coe_mapCLM_apply, smul_apply, one_apply_eq_self, inner_smul_right,
      inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, hsq, ← mul_assoc, hdc]

/-- **Independence of characters, general form.** Let `(πᵢ)` be irreducible unitary representations
of a group `G` and let `Φᵢ(a)`, for `a` in a complex vector space `A`, be operators into the space
of `πᵢ` that are linear in `a`. Suppose that `G` acts on the parameters: for all `g` and `a` there
is `a'` with `Φᵢ(a') = πᵢ(g) ∘ Φᵢ(a)` for every `i`. Let the coefficients `cᵢ` depend only on the
unitary equivalence class of `πᵢ`, as they do when the `πᵢ` are pairwise inequivalent.

If `Φᵢ(a)` is Hilbert–Schmidt whenever `cᵢ ≠ 0`, and `∑ᵢ cᵢ ‖Φᵢ(a)‖_HS² = 0` for every `a`, then
`Φᵢ = 0` for every `i` with `cᵢ ≠ 0`. -/
theorem eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    (hπ : ∀ i, (π i).IsUnitary) (hirr : ∀ i, (π i).IsTopologicallyIrreducible) {c : ι → ℂ}
    (hc : ∀ i j, (π i).UnitarilyEquivalent (π j) → c i = c j)
    (Φ : ∀ i, A →ₗ[ℂ] E i →L[ℂ] H i) (hΦ : ∀ g a, ∃ a', ∀ i, Φ i a' = π i g ∘L Φ i a)
    (hHS : ∀ a i, c i ≠ 0 → Φ i a ∈ ((hilbertSchmidt ℂ).operatorGauge (E i) (H i)).finiteSubmodule)
    (h0 : ∀ a, HasSum (fun i ↦ c i * ((Φ i a).hilbertSchmidtNorm : ℂ) ^ 2) 0) {i : ι}
    (hi : c i ≠ 0) : Φ i = 0 := by
  choose κ b _ using fun i ↦ exists_hilbertBasis ℂ (E i)
  let Ψ : A →ₗ[ℂ] ∀ p : Σ i, κ i, H p.1 :=
    { toFun a p := Φ p.1 a (b p.1 p.2)
      map_add' a a' := by ext p; simp
      map_smul' z a := by ext p; simp }
  have hzero := smul_apply_eq_zero_of_hasSum (π := fun p : Σ i, κ i ↦ π p.1)
    (c := fun p ↦ c p.1)
    (fun p ↦ hπ p.1) (fun p ↦ hirr p.1) (fun p q ↦ hc p.1 q.1) Ψ
    (fun g a ↦ (hΦ g a).imp fun a' ha' p ↦ by simp [Ψ, ha'])
    fun a ↦ hasSum_sigma_mul_sq_norm_apply b (T := fun i ↦ Φ i a) (hHS a) (h0 a)
  ext a v
  refine congr($((b i).ext_continuousLinearMap (A := Φ i a) (B := 0) fun k ↦ ?_) v)
  simpa [Ψ, hi] using hzero a ⟨i, k⟩

end Abstract

section Integrated

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [MeasurableMul G] (μ : Measure G)
  {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {π : ∀ i, ContRepresentation ℂ G (H i)}

/-- **Independence of characters on a space of test functions.** Let `(πᵢ)` be strongly continuous
irreducible unitary representations of `G`, let `𝓕` be a subspace of `C_c(G)` that is stable under
left translation, and let the coefficients `cᵢ` depend only on the unitary equivalence class of
`πᵢ`, as they do when the `πᵢ` are pairwise inequivalent. Suppose that for `cᵢ ≠ 0` all `πᵢ(f)` with
`f ∈ 𝓕` are Hilbert–Schmidt and one of them is not zero. If `∑ᵢ cᵢ ‖πᵢ(f)‖_HS² = 0` for every
`f ∈ 𝓕`, then `c = 0`. -/
theorem eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_of_submodule
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {𝓕 : Submodule ℂ C_c(G, ℂ)}
    (h𝓕 : ∀ g, ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ x, f' x = f (g⁻¹ * x))
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hirr : ∀ i, (π i).IsTopologicallyIrreducible) {c : ι → ℂ}
    (hc : ∀ i j, (π i).UnitarilyEquivalent (π j) → c i = c j)
    (hHS : ∀ i, c i ≠ 0 → ∀ f ∈ 𝓕, integratedOperatorCc (π i) (hπc i) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule)
    (hne : ∀ i, c i ≠ 0 → ∃ f ∈ 𝓕, integratedOperatorCc (π i) (hπc i) μ f ≠ 0)
    (h0 : ∀ f ∈ 𝓕, HasSum (fun i ↦
      c i * ((integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm : ℂ) ^ 2) 0) :
    c = 0 := by
  ext i
  by_contra hi
  obtain ⟨f, hf, hne⟩ := hne i hi
  let Φ (i : ι) : 𝓕 →ₗ[ℂ] H i →L[ℂ] H i := integratedOperatorCc (π i) (hπc i) μ ∘ₗ 𝓕.subtype
  have hΦ (i : ι) (f : 𝓕) : Φ i f = integratedOperatorCc (π i) (hπc i) μ f := by simp [Φ]
  have htr (g : G) (f : 𝓕) : ∃ f' : 𝓕, ∀ i, Φ i f' = π i g ∘L Φ i f := by
    obtain ⟨f', hf', hff'⟩ := h𝓕 g f f.property
    refine ⟨⟨f', hf'⟩, fun i ↦ ?_⟩
    rw [hΦ, hΦ, comp_integratedOperatorCc _ _ μ (measurePreserving_mul_left μ g) hff']
  have h : Φ i = 0 := eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm (E := H) (A := 𝓕) hπ hirr hc Φ htr
    (fun f i hi ↦ by rw [hΦ]; exact hHS i hi f f.property)
    (fun f ↦ by simpa only [hΦ] using h0 f f.property) hi
  exact hne (by rw [← hΦ i ⟨f, hf⟩, h, LinearMap.zero_apply])

/-- **Independence of characters.** Let `(πᵢ)` be strongly continuous irreducible unitary
representations of a locally compact group, and let the coefficients `cᵢ` depend only on the unitary
equivalence class of `πᵢ`, as they do when the `πᵢ` are pairwise inequivalent. Suppose that all
`πᵢ(f)` with `cᵢ ≠ 0` are Hilbert–Schmidt. If `∑ᵢ cᵢ ‖πᵢ(f)‖_HS² = 0` for every continuous `f` with
compact support, then `c = 0`. -/
theorem eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_integratedOperatorCc [IsTopologicalGroup G]
    [LocallyCompactSpace G] [μ.IsHaarMeasure]
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hirr : ∀ i, (π i).IsTopologicallyIrreducible) {c : ι → ℂ}
    (hc : ∀ i j, (π i).UnitarilyEquivalent (π j) → c i = c j)
    (hHS : ∀ f i, c i ≠ 0 → integratedOperatorCc (π i) (hπc i) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule)
    (h0 : ∀ f, HasSum (fun i ↦
      c i * ((integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm : ℂ) ^ 2) 0) :
    c = 0 := by
  refine eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_of_submodule μ (𝓕 := ⊤)
    (fun g f _ ↦ ⟨f.comp (Homeomorph.mulLeft g⁻¹).toCocompactMap, Submodule.mem_top, by simp⟩)
    hπ hπc hirr hc (fun i hi f _ ↦ hHS f i hi) (fun i _ ↦ ?_) fun f _ ↦ h0 f
  have := (hirr i).nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : H i)
  obtain ⟨f, hf⟩ := exists_integratedOperatorCc_apply_ne_zero (π i) (hπc i) μ hv
  exact ⟨f, Submodule.mem_top, fun h ↦ hf (by simp [h])⟩

section Subspace

variable [SeparatelyContinuousMul G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  {𝓕 : Submodule ℂ C_c(G, ℂ)}

omit [MeasurableMul G] [μ.IsMulLeftInvariant] in
/-- If a member `π₀` of a class `x` of the unitary dual acts on `𝓕` by Hilbert–Schmidt operators
that are not all zero, then so does the representative of `x`. -/
private theorem mem_hilbertSchmidt_rep_and_exists_ne_zero {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] {π₀ : ContRepresentation ℂ G H₀}
    {x : UnitaryDual G} (h : π₀.UnitarilyEquivalent x.rep) (hπ₀ : ∀ v, Continuous fun g ↦ π₀ g v)
    (hHS : ∀ f ∈ 𝓕, integratedOperatorCc π₀ hπ₀ μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge H₀ H₀).finiteSubmodule)
    (hne : ∃ f ∈ 𝓕, integratedOperatorCc π₀ hπ₀ μ f ≠ 0) :
    (∀ f ∈ 𝓕, integratedOperatorCc x.rep x.continuous_rep_apply μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (RepSpace G x) (RepSpace G x)).finiteSubmodule) ∧
    ∃ f ∈ 𝓕, integratedOperatorCc x.rep x.continuous_rep_apply μ f ≠ 0 := by
  refine ⟨fun f hf ↦ (h.integratedOperatorCc_mem_hilbertSchmidt_iff μ hπ₀ _ f).2 (hHS f hf), ?_⟩
  refine hne.imp fun f hf ↦ ⟨hf.1, fun h0 ↦ hf.2 ?_⟩
  rw [← hilbertSchmidtNorm_eq_zero_iff (hHS f hf.1),
    ← h.hilbertSchmidtNorm_integratedOperatorCc μ hπ₀ x.continuous_rep_apply, h0,
    ContinuousLinearMap.hilbertSchmidtNorm_zero]

/-- **Independence of characters on the unitary dual.** Let `𝓕` be a subspace of `C_c(G)` that is
stable under left translation, and let `c` be a function on the unitary dual. Suppose that for
`c x ≠ 0` the representative `ρ` of the class `x` acts on `𝓕` by Hilbert–Schmidt operators that are
not all zero. If `∑ₓ c x ‖ρ(f)‖_HS² = 0` for every `f ∈ 𝓕`, then `c = 0`. -/
theorem eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_rep
    (h𝓕 : ∀ g, ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ x, f' x = f (g⁻¹ * x)) {c : UnitaryDual G → ℂ}
    (hHS : ∀ x, c x ≠ 0 → ∀ f ∈ 𝓕, integratedOperatorCc x.rep x.continuous_rep_apply μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (RepSpace G x) (RepSpace G x)).finiteSubmodule)
    (hne : ∀ x, c x ≠ 0 → ∃ f ∈ 𝓕, integratedOperatorCc x.rep x.continuous_rep_apply μ f ≠ 0)
    (h0 : ∀ f ∈ 𝓕, HasSum (fun x ↦
      c x * ((integratedOperatorCc x.rep x.continuous_rep_apply μ f).hilbertSchmidtNorm : ℂ) ^ 2)
      0) : c = 0 := by
  -- Elaboration of the family `UnitaryDual.rep` does not find these instances by itself.
  let _ (x : UnitaryDual G) : NormedAddCommGroup (RepSpace G x) := inferInstance
  let _ (x : UnitaryDual G) : InnerProductSpace ℂ (RepSpace G x) := inferInstance
  exact eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_of_submodule μ h𝓕 (H := RepSpace G) (π := rep)
    isUnitary_rep continuous_rep_apply isTopologicallyIrreducible_rep
    (fun x y hxy ↦ by rw [← x.ofRep_rep, (ofRep_eq_iff _ _ _ y).2 hxy]) hHS hne h0

omit [MeasurableMul G] [μ.IsMulLeftInvariant] in
/-- Grouping the series `∑ᵢ cᵢ ‖πᵢ(f)‖_HS²` by the classes in the unitary dual: each class
contributes the sum of its coefficients times the squared norm for its representative. -/
private theorem hasSum_tsum_mul_rep
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hirr : ∀ i, (π i).IsTopologicallyIrreducible) {c : ι → ℂ} {f : C_c(G, ℂ)} {t : ℂ}
    (ht : HasSum (fun i ↦
      c i * ((integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm : ℂ) ^ 2) t) :
    HasSum (fun x : UnitaryDual G ↦ (∑' i : {i // (π i).UnitarilyEquivalent x.rep}, c i) *
      ((integratedOperatorCc x.rep x.continuous_rep_apply μ f).hilbertSchmidtNorm : ℂ) ^ 2) t := by
  convert ht.tsum_fiberwise fun i ↦ ofRep (π i) (hπ i) (hπc i) (hirr i) with x
  have hx (i : ι) : ofRep (π i) (hπ i) (hπc i) (hirr i) = x ↔ (π i).UnitarilyEquivalent x.rep :=
    ofRep_eq_iff ..
  rw [← tsum_mul_right, ← (Equiv.subtypeEquivRight hx).tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rw [((hx _).1 i.property).hilbertSchmidtNorm_integratedOperatorCc μ (hπc _)
    x.continuous_rep_apply f, Equiv.subtypeEquivRight_apply_coe]

/-- **Independence of characters, with repetitions.** Let `(πᵢ)` be strongly continuous irreducible
unitary representations of `G`, possibly equivalent to each other, and let `𝓕` be a subspace of
`C_c(G)` that is stable under left translation. Suppose that for `cᵢ ≠ 0` all `πᵢ(f)` with `f ∈ 𝓕`
are Hilbert–Schmidt and one of them is not zero. If `∑ᵢ cᵢ ‖πᵢ(f)‖_HS² = 0` for every `f ∈ 𝓕`, then
the coefficients of each unitary equivalence class are summable and add up to zero. -/
theorem hasSum_unitarilyEquivalent_zero
    (h𝓕 : ∀ g, ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ x, f' x = f (g⁻¹ * x))
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hirr : ∀ i, (π i).IsTopologicallyIrreducible) {c : ι → ℂ}
    (hHS : ∀ i, c i ≠ 0 → ∀ f ∈ 𝓕, integratedOperatorCc (π i) (hπc i) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule)
    (hne : ∀ i, c i ≠ 0 → ∃ f ∈ 𝓕, integratedOperatorCc (π i) (hπc i) μ f ≠ 0)
    (h0 : ∀ f ∈ 𝓕, HasSum (fun i ↦
      c i * ((integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm : ℂ) ^ 2) 0) (i : ι) :
    HasSum (fun j : {j // (π j).UnitarilyEquivalent (π i)} ↦ c j) 0 := by
  -- It suffices to consider the classes of the unitary dual.
  suffices h : ∀ x : UnitaryDual G,
      HasSum (fun j : {j // (π j).UnitarilyEquivalent x.rep} ↦ c j) 0 by
    have he := unitarilyEquivalent_rep_ofRep (hπ i) (hπc i) (hirr i)
    exact (Equiv.subtypeEquivRight fun j ↦ (⟨fun h ↦ h.trans he.symm, fun h ↦ h.trans he⟩ :
      (π j).UnitarilyEquivalent (π i) ↔ _)).hasSum_iff.2 (h _)
  have key (x : UnitaryDual G) (j : {j // (π j).UnitarilyEquivalent x.rep}) (hj : c j ≠ 0) :=
    mem_hilbertSchmidt_rep_and_exists_ne_zero μ j.property (hπc j) (hHS j hj) (hne j hj)
  have hex (x : UnitaryDual G)
      (hx : ∑' j : {j // (π j).UnitarilyEquivalent x.rep}, c j ≠ 0) :
      ∃ j : {j // (π j).UnitarilyEquivalent x.rep}, c j ≠ 0 := by
    by_contra! h
    exact hx (by simp [h])
  have hzero := eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_rep μ h𝓕
    (fun x hx ↦ (hex x hx).elim fun j hj ↦ (key x j hj).1)
    (fun x hx ↦ (hex x hx).elim fun j hj ↦ (key x j hj).2)
    fun f hf ↦ hasSum_tsum_mul_rep μ hπ hπc hirr (h0 f hf)
  intro x
  by_cases hx : ∀ j : {j // (π j).UnitarilyEquivalent x.rep}, c j = 0
  · simp [hx, hasSum_zero]
  obtain ⟨j, hj⟩ := not_forall.1 hx
  obtain ⟨hHSx, f, hf, hfx⟩ := key x j hj
  exact (summable_unitarilyEquivalent_of_summable_mul_sq_hilbertSchmidtNorm μ hπc
    x.continuous_rep_apply (h0 f hf).summable
    ((hilbertSchmidtNorm_eq_zero_iff (hHSx f hf)).not.2 hfx)).hasSum_iff.2 (congrFun hzero x)

omit [MeasurableMul G] [μ.IsMulLeftInvariant] in
/-- A family with convergent character on `𝓕` has only finitely many members in each class of the
unitary dual. -/
private theorem finite_unitarilyEquivalent_rep (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hHS : ∀ i, ∀ f ∈ 𝓕, integratedOperatorCc (π i) (hπc i) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule)
    (hne : ∀ i, ∃ f ∈ 𝓕, integratedOperatorCc (π i) (hπc i) μ f ≠ 0)
    (hs : ∀ f ∈ 𝓕, Summable fun i ↦
      (integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm ^ 2) (x : UnitaryDual G) :
    Finite {i // (π i).UnitarilyEquivalent x.rep} := by
  obtain _ | ⟨i, hi⟩ := isEmpty_or_nonempty {i // (π i).UnitarilyEquivalent x.rep}
  · infer_instance
  obtain ⟨hHSx, f, hf, hfx⟩ :=
    mem_hilbertSchmidt_rep_and_exists_ne_zero μ hi (hπc i) (hHS i) (hne i)
  exact finite_setOf_unitarilyEquivalent_of_summable μ hπc x.continuous_rep_apply (hs f hf)
    ((hilbertSchmidtNorm_eq_zero_iff (hHSx f hf)).not.2 hfx)

section Comparison

variable {κ : Type*} {K : κ → Type*} [∀ j, NormedAddCommGroup (K j)]
  [∀ j, InnerProductSpace ℂ (K j)] [∀ j, CompleteSpace (K j)]
  {ρ : ∀ j, ContRepresentation ℂ G (K j)}

/-- **Families of representations are determined by their character.** Let `(πᵢ)` and `(ρⱼ)` be
families of strongly continuous irreducible unitary representations of `G`, and let `𝓕` be a
subspace of `C_c(G)` that is stable under left translation. Suppose that each member acts on `𝓕` by
Hilbert–Schmidt operators that are not all zero. If `∑ᵢ ‖πᵢ(f)‖_HS² = ∑ⱼ ‖ρⱼ(f)‖_HS²`, with both
series convergent, for every `f ∈ 𝓕`, then there is a bijection `e` of the index types such that
`πᵢ` is unitarily equivalent to `ρ (e i)` for every `i`. -/
theorem exists_equiv_unitarilyEquivalent_of_hasSum_sq_hilbertSchmidtNorm
    (h𝓕 : ∀ g, ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ x, f' x = f (g⁻¹ * x))
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hπi : ∀ i, (π i).IsTopologicallyIrreducible)
    (hπHS : ∀ i, ∀ f ∈ 𝓕, integratedOperatorCc (π i) (hπc i) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule)
    (hπne : ∀ i, ∃ f ∈ 𝓕, integratedOperatorCc (π i) (hπc i) μ f ≠ 0)
    (hρ : ∀ j, (ρ j).IsUnitary) (hρc : ∀ j v, Continuous fun g ↦ ρ j g v)
    (hρi : ∀ j, (ρ j).IsTopologicallyIrreducible)
    (hρHS : ∀ j, ∀ f ∈ 𝓕, integratedOperatorCc (ρ j) (hρc j) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (K j) (K j)).finiteSubmodule)
    (hρne : ∀ j, ∃ f ∈ 𝓕, integratedOperatorCc (ρ j) (hρc j) μ f ≠ 0)
    (h : ∀ f ∈ 𝓕, ∃ t,
      HasSum (fun i ↦ (integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm ^ 2) t ∧
      HasSum (fun j ↦ (integratedOperatorCc (ρ j) (hρc j) μ f).hilbertSchmidtNorm ^ 2) t) :
    ∃ e : ι ≃ κ, ∀ i, (π i).UnitarilyEquivalent (ρ (e i)) := by
  have hcard : (fun x : UnitaryDual G ↦ (Nat.card {i // (π i).UnitarilyEquivalent x.rep} : ℂ) -
      Nat.card {j // (ρ j).UnitarilyEquivalent x.rep}) = 0 := by
    have key (x : UnitaryDual G) (hx : (Nat.card {i // (π i).UnitarilyEquivalent x.rep} : ℂ) -
        Nat.card {j // (ρ j).UnitarilyEquivalent x.rep} ≠ 0) :
        (∀ f ∈ 𝓕, integratedOperatorCc x.rep x.continuous_rep_apply μ f ∈
          ((hilbertSchmidt ℂ).operatorGauge (RepSpace G x) (RepSpace G x)).finiteSubmodule) ∧
        ∃ f ∈ 𝓕, integratedOperatorCc x.rep x.continuous_rep_apply μ f ≠ 0 := by
      obtain _ | ⟨i, hi⟩ := isEmpty_or_nonempty {i // (π i).UnitarilyEquivalent x.rep}
      · obtain _ | ⟨j, hj⟩ := isEmpty_or_nonempty {j // (ρ j).UnitarilyEquivalent x.rep}
        · simp at hx
        · exact mem_hilbertSchmidt_rep_and_exists_ne_zero μ hj (hρc j) (hρHS j) (hρne j)
      · exact mem_hilbertSchmidt_rep_and_exists_ne_zero μ hi (hπc i) (hπHS i) (hπne i)
    refine eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_rep μ h𝓕 (fun x hx ↦ (key x hx).1)
      (fun x hx ↦ (key x hx).2) fun f hf ↦ ?_
    obtain ⟨t, h1, h2⟩ := h f hf
    have := (hasSum_tsum_mul_rep μ hπ hπc hπi (c := 1)
      (by simpa using Complex.hasSum_ofReal.2 h1)).sub
        (hasSum_tsum_mul_rep μ hρ hρc hρi (c := 1) (by simpa using Complex.hasSum_ofReal.2 h2))
    rw [sub_self] at this
    simpa [sub_mul, tsum_const] using this
  have he (x : UnitaryDual G) : Nonempty ({i // ofRep (π i) (hπ i) (hπc i) (hπi i) = x}
      ≃ {j // ofRep (ρ j) (hρ j) (hρc j) (hρi j) = x}) := by
    simp only [ofRep_eq_iff]
    have h1 := finite_unitarilyEquivalent_rep μ hπc hπHS hπne
      (fun f hf ↦ (h f hf).choose_spec.1.summable) x
    have h2 := finite_unitarilyEquivalent_rep μ hρc hρHS hρne
      (fun f hf ↦ (h f hf).choose_spec.2.summable) x
    exact Finite.card_eq.1 (by exact_mod_cast sub_eq_zero.1 (congrFun hcard x))
  refine ⟨Equiv.ofFiberEquiv fun x ↦ (he x).some, fun i ↦ ?_⟩
  exact (ofRep_eq_ofRep_iff ..).1 (Equiv.ofFiberEquiv_map (fun x ↦ (he x).some) i).symm

/-- Let `(πᵢ)` and `(ρⱼ)` be families of strongly continuous irreducible unitary representations of
`G`, each member acting by Hilbert–Schmidt operators that are not all zero on a subspace `𝓕` of
`C_c(G)` that is stable under left translation. If `∑ᵢ ‖πᵢ(f)‖_HS² = ∑ⱼ ‖ρⱼ(f)‖_HS²`, with both
series convergent, for every `f ∈ 𝓕`, then the Hilbert direct sums of the two families are unitarily
equivalent. -/
theorem unitarilyEquivalent_hilbertSum_of_hasSum_sq_hilbertSchmidtNorm
    (h𝓕 : ∀ g, ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ x, f' x = f (g⁻¹ * x))
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hπi : ∀ i, (π i).IsTopologicallyIrreducible)
    (hπHS : ∀ i, ∀ f ∈ 𝓕, integratedOperatorCc (π i) (hπc i) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule)
    (hπne : ∀ i, ∃ f ∈ 𝓕, integratedOperatorCc (π i) (hπc i) μ f ≠ 0)
    (hρ : ∀ j, (ρ j).IsUnitary) (hρc : ∀ j v, Continuous fun g ↦ ρ j g v)
    (hρi : ∀ j, (ρ j).IsTopologicallyIrreducible)
    (hρHS : ∀ j, ∀ f ∈ 𝓕, integratedOperatorCc (ρ j) (hρc j) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (K j) (K j)).finiteSubmodule)
    (hρne : ∀ j, ∃ f ∈ 𝓕, integratedOperatorCc (ρ j) (hρc j) μ f ≠ 0)
    (h : ∀ f ∈ 𝓕, ∃ t,
      HasSum (fun i ↦ (integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm ^ 2) t ∧
      HasSum (fun j ↦ (integratedOperatorCc (ρ j) (hρc j) μ f).hilbertSchmidtNorm ^ 2) t) :
    (hilbertSum π hπ).UnitarilyEquivalent (hilbertSum ρ hρ) := by
  obtain ⟨e, he⟩ := exists_equiv_unitarilyEquivalent_of_hasSum_sq_hilbertSchmidtNorm μ
    h𝓕 hπ hπc hπi hπHS hπne hρ hρc hρi hρHS hρne h
  exact .hilbertSum π hπ e he hρ

end Comparison

end Subspace

end Integrated

end ContRepresentation
