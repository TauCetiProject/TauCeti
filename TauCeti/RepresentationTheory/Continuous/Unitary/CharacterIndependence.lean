/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Integrated.HilbertSchmidt
public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.RepresentationTheory.Continuous.Unitary.Dual
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.HilbertSum
import TauCeti.RepresentationTheory.Continuous.Unitary.VonNeumann

/-!
# Independence of characters of irreducible unitary representations

Let `(πᵢ)` be a family of irreducible unitary representations of a locally compact group `G`, and
suppose that every operator `πᵢ(f)`, for `f ∈ C_c(G)`, is Hilbert–Schmidt. The value of the
character of `πᵢ` at `f^* ⋆ f` is `tr πᵢ(f^* ⋆ f) = ‖πᵢ(f)‖_HS²`
(`ContRepresentation.IsUnitary.trace_integratedOperatorCc_of_mconvolution`). This file proves that
these characters are linearly independent, also for infinite linear combinations: if the `πᵢ` are
pairwise inequivalent and `∑ᵢ cᵢ ‖πᵢ(f)‖_HS² = 0`, with a convergent series, for every `f`, then
every `cᵢ` vanishes. With repetitions the coefficients of each equivalence class add up to zero.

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
* `ContRepresentation.eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_integratedOperatorCc`:
  independence of characters for coefficients that depend only on the equivalence class.
* `ContRepresentation.tsum_unitarilyEquivalent_eq_zero`: for arbitrary coefficients, the sum over
  each equivalence class vanishes.
* `ContRepresentation.exists_equiv_unitarilyEquivalent_of_hasSum_sq_hilbertSchmidtNorm`: families
  with the same character are equivalent member by member along a bijection of the index types.
* `ContRepresentation.unitarilyEquivalent_hilbertSum_of_hasSum_sq_hilbertSchmidtNorm`: their
  Hilbert direct sums are unitarily equivalent.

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

open MeasureTheory TauCeti TauCeti.OperatorIdealFamily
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
  have hΨ' (a : A) (i : ι) : Ψ' a i = (√‖c i‖ : ℂ) • Ψ a i := rfl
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

/-- Expanding the Hilbert–Schmidt norms of a family of operators `T i` in Hilbert bases of the
sources turns the series `∑ᵢ c i ‖T i‖_HS²` into a series over all columns.
Only the members with `c i ≠ 0` need to be Hilbert–Schmidt. -/
private theorem hasSum_sigma_mul_sq_norm_apply {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {κ : ι → Type*}
    (b : ∀ i, HilbertBasis (κ i) ℂ (E i)) {T : ∀ i, E i →L[ℂ] H i} {c : ι → ℂ} {s : ℂ}
    (hT : ∀ i, c i ≠ 0 → T i ∈ ((hilbertSchmidt ℂ).operatorGauge (E i) (H i)).finiteSubmodule)
    (h : HasSum (fun i ↦ c i * ((T i).hilbertSchmidtNorm : ℂ) ^ 2) s) :
    HasSum (fun p : Σ i, κ i ↦ c p.1 * (‖T p.1 (b p.1 p.2)‖ : ℂ) ^ 2) s := by
  have hcol (z : ι → ℂ) (hz : ∀ i, c i = 0 → z i = 0) (i : ι) :
      HasSum (fun k ↦ z i * (‖T i (b i k)‖ : ℂ) ^ 2)
        (z i * ((T i).hilbertSchmidtNorm : ℂ) ^ 2) := by
    by_cases hi : c i = 0
    · simp [hz i hi, hasSum_zero]
    · exact_mod_cast (Complex.hasSum_ofReal.2 ((T i).hasSum_sq_norm_apply (b i)
        ((mem_finiteSubmodule_hilbertSchmidt_iff _ _).1 (hT i hi)))).mul_left (z i)
  have hnorm (i : ι) : HasSum (fun k ↦ ‖c i‖ * ‖T i (b i k)‖ ^ 2)
      (‖c i‖ * (T i).hilbertSchmidtNorm ^ 2) := by
    exact_mod_cast hcol (fun i ↦ ‖c i‖) (by simp) i
  have hsum : Summable fun p : Σ i, κ i ↦ ‖c p.1‖ * ‖T p.1 (b p.1 p.2)‖ ^ 2 := by
    refine (summable_sigma_of_nonneg fun p ↦ by positivity).2 ⟨fun i ↦ (hnorm i).summable, ?_⟩
    simpa [(hnorm _).tsum_eq] using h.summable.norm
  have hs : Summable fun p : Σ i, κ i ↦ c p.1 * (‖T p.1 (b p.1 p.2)‖ : ℂ) ^ 2 :=
    .of_norm (by simpa using hsum)
  exact (hs.hasSum.sigma (hcol c fun _ ↦ id)).unique h ▸ hs.hasSum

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

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure]
  {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {π : ∀ i, ContRepresentation ℂ G (H i)}

/-- **Independence of characters.** Let `(πᵢ)` be strongly continuous irreducible unitary
representations of a locally compact group, and let the coefficients `cᵢ` depend only on the unitary
equivalence class of `πᵢ`, as they do when the `πᵢ` are pairwise inequivalent. Suppose that all
`πᵢ(f)` with `cᵢ ≠ 0` are Hilbert–Schmidt. If `∑ᵢ cᵢ ‖πᵢ(f)‖_HS² = 0` for every continuous `f` with
compact support, then `c = 0`. -/
theorem eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_integratedOperatorCc
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hirr : ∀ i, (π i).IsTopologicallyIrreducible) {c : ι → ℂ}
    (hc : ∀ i j, (π i).UnitarilyEquivalent (π j) → c i = c j)
    (hHS : ∀ f i, c i ≠ 0 → integratedOperatorCc (π i) (hπc i) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule)
    (h0 : ∀ f, HasSum (fun i ↦
      c i * ((integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm : ℂ) ^ 2) 0) :
    c = 0 := by
  ext i
  by_contra hi
  have h := eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm hπ hirr hc
    (fun i ↦ integratedOperatorCc (π i) (hπc i) μ) (fun g f ↦
      ⟨f.comp (Homeomorph.mulLeft g⁻¹).toCocompactMap, fun i ↦
        (comp_integratedOperatorCc _ _ μ (measurePreserving_mul_left μ g) fun x ↦ by simp).symm⟩)
    hHS h0 hi
  have := (hirr i).nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : H i)
  obtain ⟨f, hf⟩ := exists_integratedOperatorCc_apply_ne_zero (π i) (hπc i) μ hv
  exact hf (by simp [h])

/-- **Independence of characters, with repetitions.** Let `(πᵢ)` be strongly continuous irreducible
unitary representations of a locally compact group, possibly equivalent to each other, such that
all `πᵢ(f)` with `cᵢ ≠ 0` are Hilbert–Schmidt. If `∑ᵢ cᵢ ‖πᵢ(f)‖_HS² = 0` for every continuous `f`
with compact support, then the coefficients of each unitary equivalence class add up to zero. -/
theorem tsum_unitarilyEquivalent_eq_zero
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hirr : ∀ i, (π i).IsTopologicallyIrreducible) {c : ι → ℂ}
    (hHS : ∀ f i, c i ≠ 0 → integratedOperatorCc (π i) (hπc i) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule)
    (h0 : ∀ f, HasSum (fun i ↦
      c i * ((integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm : ℂ) ^ 2) 0) (i : ι) :
    ∑' j : {j // (π j).UnitarilyEquivalent (π i)}, c j = 0 := by
  let r : Setoid ι :=
    ⟨fun i j ↦ (π i).UnitarilyEquivalent (π j), fun _ ↦ .refl _, .symm, .trans⟩
  let q : ι → Quotient r := Quotient.mk r
  have hq (j : ι) : (π j).UnitarilyEquivalent (π (q j).out) := (Quotient.mk_out (s := r) j).symm
  have hfib (x : Quotient r) (j : q ⁻¹' {x}) : (π j).UnitarilyEquivalent (π x.out) := by
    obtain ⟨j, rfl⟩ := j
    exact hq j
  have key := eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_integratedOperatorCc μ
    (π := fun x : Quotient r ↦ π x.out) (c := fun x ↦ ∑' j : q ⁻¹' {x}, c j)
    (fun x ↦ hπ _) (fun x ↦ hπc _) (fun x ↦ hirr _)
    (fun x y h ↦ by rw [Quotient.out_equiv_out (s := r).1 h]) (fun f x hx ↦ ?_) (fun f ↦ ?_)
  · have : q ⁻¹' {q i} = {j | (π j).UnitarilyEquivalent (π i)} := by
      ext j
      exact Quotient.eq (r := r)
    have hi := congrFun key (q i)
    rwa [this] at hi
  · obtain ⟨j, hj⟩ : ∃ j : q ⁻¹' {x}, c j ≠ 0 := by
      by_contra! h
      exact hx (by simp [h])
    exact ((hfib x j).integratedOperatorCc_mem_hilbertSchmidt_iff μ (hπc _) (hπc _) f).2
      (hHS f j hj)
  · convert (h0 f).tsum_fiberwise q with x
    rw [← tsum_mul_right]
    refine tsum_congr fun j ↦ ?_
    rw [(hfib x j).hilbertSchmidtNorm_integratedOperatorCc μ (hπc _) (hπc _) f]

section Comparison

variable {κ : Type*} {K : κ → Type*} [∀ j, NormedAddCommGroup (K j)]
  [∀ j, InnerProductSpace ℂ (K j)] [∀ j, CompleteSpace (K j)]
  {ρ : ∀ j, ContRepresentation ℂ G (K j)}

omit [LocallyCompactSpace G] in
open UnitaryDual in
/-- Grouping the series `∑ᵢ ‖πᵢ(f)‖_HS²` by the classes in the unitary dual: each class contributes
its multiplicity times the squared norm for its representative. -/
private theorem hasSum_natCard_mul
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hirr : ∀ i, (π i).IsTopologicallyIrreducible) {f : C_c(G, ℂ)} {t : ℝ}
    (ht : HasSum (fun i ↦ (integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm ^ 2) t) :
    HasSum (fun x : UnitaryDual G ↦ (Nat.card {i // (π i).UnitarilyEquivalent x.rep} : ℝ) *
      (integratedOperatorCc x.rep x.continuous_rep_apply μ f).hilbertSchmidtNorm ^ 2) t := by
  convert ht.tsum_fiberwise fun i ↦ ofRep (π i) (hπ i) (hπc i) (hirr i) with x
  have hx (i : ι) : ofRep (π i) (hπ i) (hπc i) (hirr i) = x ↔ (π i).UnitarilyEquivalent x.rep :=
    ofRep_eq_iff ..
  rw [tsum_congr fun j ↦ by
    rw [← ((hx _).1 j.property).hilbertSchmidtNorm_integratedOperatorCc μ (hπc _)
      x.continuous_rep_apply f], tsum_const, nsmul_eq_mul]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ (hx i).symm)

/-- **Families of representations are determined by their character.** Let `(πᵢ)` and `(ρⱼ)` be
families of strongly continuous irreducible unitary representations of a locally compact group on
which every continuous `f` with compact support acts by Hilbert–Schmidt operators. If
`∑ᵢ ‖πᵢ(f)‖_HS² = ∑ⱼ ‖ρⱼ(f)‖_HS²`, with both series convergent, for every `f`, then there is a
bijection `e` of the index types such that `πᵢ` is unitarily equivalent to `ρ (e i)` for every `i`.
-/
theorem exists_equiv_unitarilyEquivalent_of_hasSum_sq_hilbertSchmidtNorm
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hπi : ∀ i, (π i).IsTopologicallyIrreducible)
    (hπHS : ∀ f i, integratedOperatorCc (π i) (hπc i) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule)
    (hρ : ∀ j, (ρ j).IsUnitary) (hρc : ∀ j v, Continuous fun g ↦ ρ j g v)
    (hρi : ∀ j, (ρ j).IsTopologicallyIrreducible)
    (hρHS : ∀ f j, integratedOperatorCc (ρ j) (hρc j) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (K j) (K j)).finiteSubmodule)
    (h : ∀ f, ∃ t,
      HasSum (fun i ↦ (integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm ^ 2) t ∧
      HasSum (fun j ↦ (integratedOperatorCc (ρ j) (hρc j) μ f).hilbertSchmidtNorm ^ 2) t) :
    ∃ e : ι ≃ κ, ∀ i, (π i).UnitarilyEquivalent (ρ (e i)) := by
  -- Elaboration of the family `UnitaryDual.rep` does not find these instances by itself.
  let _ (x : UnitaryDual G) : NormedAddCommGroup (UnitaryDual.RepSpace G x) := inferInstance
  let _ (x : UnitaryDual G) : InnerProductSpace ℂ (UnitaryDual.RepSpace G x) := inferInstance
  have hcard : (fun x : UnitaryDual G ↦ (Nat.card {i // (π i).UnitarilyEquivalent x.rep} : ℂ) -
      Nat.card {j // (ρ j).UnitarilyEquivalent x.rep}) = 0 := by
    refine eq_zero_of_hasSum_mul_sq_hilbertSchmidtNorm_integratedOperatorCc μ
      (H := UnitaryDual.RepSpace G) (π := UnitaryDual.rep)
      UnitaryDual.isUnitary_rep UnitaryDual.continuous_rep_apply
      UnitaryDual.isTopologicallyIrreducible_rep (fun x y hxy ↦ ?_) (fun f x hx ↦ ?_) fun f ↦ ?_
    · rw [← x.ofRep_rep, (UnitaryDual.ofRep_eq_iff _ _ _ y).2 hxy]
    · by_contra hf
      have h1 : IsEmpty {i // (π i).UnitarilyEquivalent x.rep} := ⟨fun i ↦ hf <|
        (i.property.integratedOperatorCc_mem_hilbertSchmidt_iff μ (hπc i) _ f).2 (hπHS f i)⟩
      have h2 : IsEmpty {j // (ρ j).UnitarilyEquivalent x.rep} := ⟨fun j ↦ hf <|
        (j.property.integratedOperatorCc_mem_hilbertSchmidt_iff μ (hρc j) _ f).2 (hρHS f j)⟩
      simp at hx
    · obtain ⟨t, h1, h2⟩ := h f
      have := (hasSum_natCard_mul μ hπ hπc hπi h1).sub (hasSum_natCard_mul μ hρ hρc hρi h2)
      rw [sub_self, ← Complex.hasSum_ofReal] at this
      simpa [sub_mul] using this
  have he (x : UnitaryDual G) : Nonempty ({i // UnitaryDual.ofRep (π i) (hπ i) (hπc i) (hπi i) = x}
      ≃ {j // UnitaryDual.ofRep (ρ j) (hρ j) (hρc j) (hρi j) = x}) := by
    simp only [UnitaryDual.ofRep_eq_iff]
    have := x.isTopologicallyIrreducible_rep.nontrivial
    have h1 : Finite {i // (π i).UnitarilyEquivalent x.rep} :=
      finite_setOf_unitarilyEquivalent_of_summable μ x.rep hπc hπHS fun f ↦
        (h f).choose_spec.1.summable
    have h2 : Finite {j // (ρ j).UnitarilyEquivalent x.rep} :=
      finite_setOf_unitarilyEquivalent_of_summable μ x.rep hρc hρHS fun f ↦
        (h f).choose_spec.2.summable
    exact Finite.card_eq.1 (by exact_mod_cast sub_eq_zero.1 (congrFun hcard x))
  refine ⟨Equiv.ofFiberEquiv fun x ↦ (he x).some, fun i ↦ ?_⟩
  exact (UnitaryDual.ofRep_eq_ofRep_iff ..).1 (Equiv.ofFiberEquiv_map (fun x ↦ (he x).some) i).symm

/-- Two families of strongly continuous irreducible unitary representations on which every
continuous `f` with compact support acts by Hilbert–Schmidt operators have unitarily equivalent
Hilbert direct sums if `∑ᵢ ‖πᵢ(f)‖_HS² = ∑ⱼ ‖ρⱼ(f)‖_HS²`, with both series convergent, for every
`f`. -/
theorem unitarilyEquivalent_hilbertSum_of_hasSum_sq_hilbertSchmidtNorm
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hπi : ∀ i, (π i).IsTopologicallyIrreducible)
    (hπHS : ∀ f i, integratedOperatorCc (π i) (hπc i) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule)
    (hρ : ∀ j, (ρ j).IsUnitary) (hρc : ∀ j v, Continuous fun g ↦ ρ j g v)
    (hρi : ∀ j, (ρ j).IsTopologicallyIrreducible)
    (hρHS : ∀ f j, integratedOperatorCc (ρ j) (hρc j) μ f ∈
      ((hilbertSchmidt ℂ).operatorGauge (K j) (K j)).finiteSubmodule)
    (h : ∀ f, ∃ t,
      HasSum (fun i ↦ (integratedOperatorCc (π i) (hπc i) μ f).hilbertSchmidtNorm ^ 2) t ∧
      HasSum (fun j ↦ (integratedOperatorCc (ρ j) (hρc j) μ f).hilbertSchmidtNorm ^ 2) t) :
    (hilbertSum π hπ).UnitarilyEquivalent (hilbertSum ρ hρ) := by
  obtain ⟨e, he⟩ := exists_equiv_unitarilyEquivalent_of_hasSum_sq_hilbertSchmidtNorm μ
    hπ hπc hπi hπHS hρ hρc hρi hρHS h
  exact .hilbertSum π hπ e he hρ

end Comparison

end Integrated

end ContRepresentation
