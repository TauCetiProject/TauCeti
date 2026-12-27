/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Derivation.PBasis
public import TauCeti.RingTheory.Kaehler.DualDerivation
public import TauCeti.RingTheory.Kaehler.Frobenius.Basic
import Mathlib.Algebra.CharP.Algebra
import TauCeti.Algebra.CharP.Lemmas

/-!
# `p`-bases and Kähler differentials

Let `k` be a field of prime characteristic `p` and `R` a commutative ring with an algebra map into
`k` whose image lies in the Frobenius subfield `k ^ p = (frobenius k p).fieldRange` (for instance,
`R = ℤ`, `R = ZMod p`, `R = k ^ p`, or any perfect ring `R` of characteristic `p`).

Every `R`-derivation out of `k` vanishes on `k ^ p`, so `Ω[k⁄R]` is canonically isomorphic to
`Ω[k⁄k ^ p]`. From a `p`-basis `b : ι → k`, the coordinate `k ^ p`-derivations
`hb.coordDerivation j` lift to dual forms on `Ω[k⁄R]`, showing that `D R k ∘ b` is a `k`-basis of
`Ω[k⁄R]`, and evaluation on `b` identifies `Derivation R k M` with `ι → M`. Combining this with
the existence of possibly infinite `p`-bases yields the equivalences between `p`-independence and
`k`-linear independence of differentials, between `p`-bases and `k`-bases of `Ω[k⁄R]`, the kernel
identification `ker (D R k) = k ^ p`, the finiteness criterion
`FiniteDimensional k Ω[k⁄R] ↔ FiniteDimensional (frobenius k p).fieldRange k`, and the degree
formula `[k : k ^ p] = p ^ dim_k Ω[k⁄R]` when `[k : k ^ p]` is finite. For an integrally closed
domain `A` over a perfect ring of characteristic `p`, the kernel of `D R A` is again the set of
`p`-th powers: a `p`-th root exists in the fraction field, and it is integral over `A`.

## Main definitions

* `TauCeti.IsPBasis.kaehlerBasis`: the `k`-basis `i ↦ D R k (b i)` of `Ω[k⁄R]` associated to a
  `p`-basis `b`.
* `TauCeti.IsPBasis.derivationEquiv`: evaluation on `b` as a `k`-linear equivalence
  `Derivation R k M ≃ₗ[k] (ι → M)`.

## Main results

* `TauCeti.IsPBasis.linearIndependent_D`: the differentials `{D R k (b i)}` of a `p`-basis are
  linearly independent over `k`.
* `TauCeti.span_range_D_eq_top_of_adjoin_eq_top`: if `b` generates `k` over `k ^ p`, then
  `{D R k (b i)}` spans `Ω[k⁄R]`.
* `TauCeti.IsPBasis.derivationEquiv_symm_apply_basis`: the inverse of `derivationEquiv` takes
  prescribed values on `b`.
* `TauCeti.IsPBasis.coordDerivation_eq_dualDerivation`: `hb.coordDerivation j` is the derivation
  dual to `hb.kaehlerBasis` over `k ^ p`.
* `TauCeti.isPIndependent_of_linearIndependent_D`,
  `TauCeti.isPIndependent_iff_linearIndependent_D`: a family is `p`-independent iff its
  differentials are linearly independent over `k`.
* `TauCeti.mem_adjoin_fieldRange_frobenius_iff_D_mem_span`: for any family `b`,
  `x ∈ k ^ p(range b)` iff `D R k x` lies in the `k`-span of `{D R k (b i)}`.
* `TauCeti.adjoin_fieldRange_frobenius_eq_top_iff_span_D`: `k ^ p(range b) = k` iff
  `{D R k (b i)}` spans `Ω[k⁄R]`.
* `TauCeti.isPBasis_iff_linearIndependent_and_span_D`: a family is a `p`-basis iff its
  differentials form a `k`-basis of `Ω[k⁄R]`.
* `TauCeti.D_eq_zero_iff_mem_fieldRange_frobenius`: `D R k x = 0 ↔ x ∈ (frobenius k p).fieldRange`.
* `TauCeti.exists_pow_eq_iff_D_eq_zero`: in an integrally closed domain `A` over a perfect ring `R`,
  `x` is a `p`-th power if and only if `D R A x = 0`.
* `TauCeti.finiteDimensional_kaehlerDifferential_iff`: `Ω[k⁄R]` is finite-dimensional over `k` iff
  `k` is finite-dimensional over `k ^ p`.
* `TauCeti.finrank_fieldRange_frobenius_eq_pow_finrank_kaehlerDifferential`:
  `[k : k ^ p] = p ^ Module.finrank k Ω[k⁄R]` when `[k : k ^ p]` is finite.
* `TauCeti.finrank_kaehlerDifferential_le_of_rank_le_pow`: `dim_k Ω[k⁄R] ≤ n` when
  `[k : k ^ p] ≤ p ^ n`, for any base ring `R`.
* `TauCeti.log_finrank_fieldRange_frobenius_eq_finrank_kaehlerDifferential`:
  the logarithmic degree formula with no finiteness assumption.
* `TauCeti.subsingleton_kaehlerDifferential_iff_perfectRing`: `Ω[k⁄R]` vanishes iff `k` is perfect.

## References

* D. Clausen, A. Mathew, M. Morrow, *K-theory and topological cyclic homology of henselian pairs*,
  J. Amer. Math. Soc. 34 (2021), §5.1, Footnote 10.
* H. Matsumura, *Commutative Ring Theory*, second edition, Cambridge University Press, 1989, §26.
* The Stacks Project, Algebra, Definition 15.47.1 (Tag 07P1) and Lemma 15.47.2 (Tag 07P2).
-/

public section

noncomputable section

open KaehlerDifferential

namespace TauCeti

section KaehlerTheorems

variable {p : ℕ} [Fact p.Prime] {R k : Type*} [CommRing R] [Field k] [ExpChar k p] [Algebra R k]
variable {ι : Type*}

/-- The differentials `{D R k (b i)}` of a `p`-basis `b : ι → k` are linearly independent over `k`,
for any base ring `R` whose image lies in `k ^ p`. -/
theorem IsPBasis.linearIndependent_D {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    LinearIndependent k (fun i ↦ D R k (b i)) :=
  let φ : ι → Module.Dual k Ω[k⁄R] := fun j ↦
    (hb.coordDerivation j).liftKaehlerDifferential.comp
      (kaehlerEquivFieldRangeFrobenius p R k hR).toLinearMap
  LinearIndependent.of_pairwise_dual_eq_zero_one (fun i ↦ D R k (b i)) φ
    (fun i j hij ↦ by simp [φ, hij.symm])
    (fun i ↦ by simp [φ])

/-- If a family `b : ι → k` generates `k` over `k ^ p`, then `{D R k (b i)}` spans `Ω[k⁄R]`. -/
theorem span_range_D_eq_top_of_adjoin_eq_top {b : ι → k}
    (hadj : IntermediateField.adjoin (frobenius k p).fieldRange (Set.range b) = ⊤) :
    Submodule.span k (Set.range fun i ↦ D R k (b i)) = ⊤ := by
  rw [eq_top_iff, ← span_range_derivation R k, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  refine (D R k).map_mem_span_of_mem_adjoin (p := p) b ?_
  rw [hadj]
  exact IntermediateField.mem_top

/-- The differentials `{D R k (b i)}` of a `p`-basis `b : ι → k` form a `k`-basis of `Ω[k⁄R]`,
for any base ring `R` whose image lies in `k ^ p`. -/
def IsPBasis.kaehlerBasis {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    Module.Basis ι k Ω[k⁄R] :=
  Module.Basis.mk (hb.linearIndependent_D hR)
    (span_range_D_eq_top_of_adjoin_eq_top hb.adjoin_eq_top).ge

/-- Evaluating `IsPBasis.kaehlerBasis` at `i` gives the differential `D R k (b i)`. -/
@[simp]
theorem IsPBasis.kaehlerBasis_apply {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (i : ι) :
    hb.kaehlerBasis hR i = D R k (b i) := by
  rw [IsPBasis.kaehlerBasis, Module.Basis.coe_mk]

/-- Evaluating an `R`-derivation out of `k` on a `p`-basis `b : ι → k` gives a `k`-linear
equivalence `Derivation R k M ≃ₗ[k] (ι → M)` whenever the image of `R` lies in `k ^ p`. -/
def IsPBasis.derivationEquiv {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange)
    {M : Type*} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower R k M] :
    Derivation R k M ≃ₗ[k] (ι → M) :=
  (KaehlerDifferential.linearMapEquivDerivation (R := R) (S := k)).symm.trans
    ((hb.kaehlerBasis hR).constr k).symm

/-- The forward map of `IsPBasis.derivationEquiv` evaluates a derivation at each member of `b`. -/
@[simp]
theorem IsPBasis.derivationEquiv_apply {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange)
    {M : Type*} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower R k M]
    (d : Derivation R k M) (i : ι) :
    hb.derivationEquiv hR d i = d (b i) := by
  simp [IsPBasis.derivationEquiv]

/-- The inverse map of `IsPBasis.derivationEquiv` constructs the unique derivation taking prescribed
values on the `p`-basis `b`. -/
@[simp]
theorem IsPBasis.derivationEquiv_symm_apply_basis {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange)
    {M : Type*} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower R k M]
    (v : ι → M) (i : ι) :
    ((hb.derivationEquiv hR).symm v) (b i) = v i := by
  rw [← hb.derivationEquiv_apply hR ((hb.derivationEquiv hR).symm v) i,
    LinearEquiv.apply_symm_apply]

/-- If the Kähler differentials `{D R k (b i)}` are linearly independent over `k`, then `b` is
`p`-independent (without requiring the image of `R` to lie in `k ^ p`). -/
theorem isPIndependent_of_linearIndependent_D {b : ι → k}
    (hlin : LinearIndependent k (fun i ↦ D R k (b i))) : IsPIndependent p b := by
  by_contra hnot
  obtain ⟨i, hi⟩ := exists_mem_adjoin_image_compl_singleton_of_not_isPIndependent hnot
  have hmem := (D R k).map_mem_span_of_mem_adjoin (fun j : ({i}ᶜ : Set ι) ↦ b j)
    ((Set.image_eq_range b ({i}ᶜ : Set ι)).symm ▸ hi)
  rw [← Set.image_eq_range (fun j ↦ D R k (b j)) ({i}ᶜ : Set ι)] at hmem
  exact hlin.notMem_span_image (Set.notMem_compl_iff.mpr rfl) hmem

/-- A family in a field `k` of prime characteristic `p` is `p`-independent if and only if its
Kähler differentials over `R` are linearly independent over `k`, for any base ring `R` whose
image lies in `k ^ p`. -/
theorem isPIndependent_iff_linearIndependent_D
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (b : ι → k) :
    IsPIndependent p b ↔ LinearIndependent k (fun i ↦ D R k (b i)) := by
  refine ⟨fun hb ↦ ?_, isPIndependent_of_linearIndependent_D⟩
  let e : ι ≃ Set.range b := Equiv.ofInjective b hb.injective
  have hrange : IsPIndependent p ((↑) : Set.range b → k) := by
    have hcomp : (((↑) : Set.range b → k) ∘ e) = b :=
      funext fun i ↦ congrArg Subtype.val (Equiv.ofInjective_apply b hb.injective i)
    exact (isPIndependent_equiv ((↑) : Set.range b → k) e).mp (hcomp.symm ▸ hb)
  obtain ⟨t, hsub, ht⟩ := exists_isPBasis_of_isPIndependent hrange
  let f : ι → t := fun i ↦ ⟨b i, hsub ⟨i, rfl⟩⟩
  have hf : Function.Injective f := fun i j h ↦ hb.injective (congrArg Subtype.val h)
  have hcoe : (fun i ↦ D R k (b i)) = (ht.kaehlerBasis hR) ∘ f :=
    funext fun i ↦ (ht.kaehlerBasis_apply hR (f i)).symm
  rw [hcoe]
  exact (ht.kaehlerBasis hR).linearIndependent.comp f hf

private theorem mem_adjoin_of_D_mem_span_of_isPIndependent {b : ι → k}
    (hb : IsPIndependent p b) (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange)
    {x : k} (hmem : D R k x ∈ Submodule.span k (Set.range fun i ↦ D R k (b i))) :
    x ∈ IntermediateField.adjoin (frobenius k p).fieldRange (Set.range b) := by
  by_contra hx
  have hopt : IsPIndependent p (Option.elim' x b) := (isPIndependent_option_iff hb x).mpr hx
  have hopt_lin : LinearIndependent k (fun o ↦ D R k (Option.elim' x b o)) :=
    (isPIndependent_iff_linearIndependent_D hR _).mp hopt
  have hnotmem := hopt_lin.notMem_span_image (s := Set.range Option.some) (x := none) (by simp)
  rw [← Set.range_comp'] at hnotmem
  simp only [Option.elim'_some, Option.elim'_none] at hnotmem
  exact hnotmem hmem

/-- For any family `b : ι → k`, an element `x : k` lies in `k ^ p(range b)` if and only if its
differential `D R k x` lies in the `k`-linear span of `{D R k (b i)}`, for any base ring `R` whose
image lies in `k ^ p`. -/
theorem mem_adjoin_fieldRange_frobenius_iff_D_mem_span
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (b : ι → k) {x : k} :
    x ∈ IntermediateField.adjoin (frobenius k p).fieldRange (Set.range b) ↔
      D R k x ∈ Submodule.span k (Set.range fun i ↦ D R k (b i)) := by
  refine ⟨(D R k).map_mem_span_of_mem_adjoin b, fun hmem ↦ ?_⟩
  obtain ⟨t, -, -, ht_ind, hadj_t⟩ :=
    exists_isPIndependent_subset_adjoin_eq (p := p) (Set.empty_subset (Set.range b))
      (isPIndependent_empty _)
  have hle : Submodule.span k (Set.range fun i ↦ D R k (b i)) ≤
      Submodule.span k (Set.range fun y : t ↦ D R k y) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine (D R k).map_mem_span_of_mem_adjoin (p := p) ((↑) : t → k) ?_
    rw [Subtype.range_coe, hadj_t]
    exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  rw [← hadj_t, ← Subtype.range_coe (s := t)]
  exact mem_adjoin_of_D_mem_span_of_isPIndependent ht_ind hR (hle hmem)

/-- A family `b : ι → k` generates `k` over `k ^ p` if and only if its Kähler differentials
`{D R k (b i)}` span `Ω[k⁄R]`, for any base ring `R` whose image lies in `k ^ p`. -/
theorem adjoin_fieldRange_frobenius_eq_top_iff_span_D
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (b : ι → k) :
    IntermediateField.adjoin (frobenius k p).fieldRange (Set.range b) = ⊤ ↔
      Submodule.span k (Set.range fun i ↦ D R k (b i)) = ⊤ :=
  ⟨span_range_D_eq_top_of_adjoin_eq_top, fun hspan ↦ by
    rw [eq_top_iff]
    intro x _
    exact (mem_adjoin_fieldRange_frobenius_iff_D_mem_span hR b).mpr (hspan.symm ▸ ⟨⟩)⟩

/-- A family in a field `k` of prime characteristic `p` is a `p`-basis if and only if its
Kähler differentials over `R` are linearly independent and span `Ω[k⁄R]`, for any base ring `R`
whose image lies in `k ^ p`. -/
theorem isPBasis_iff_linearIndependent_and_span_D
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (b : ι → k) :
    IsPBasis p b ↔
      LinearIndependent k (fun i ↦ D R k (b i)) ∧
        Submodule.span k (Set.range fun i ↦ D R k (b i)) = ⊤ := by
  rw [isPBasis_iff_isPIndependent_and_adjoin_eq_top, isPIndependent_iff_linearIndependent_D hR,
    adjoin_fieldRange_frobenius_eq_top_iff_span_D hR]

/-- In a field `k` of prime characteristic `p`, the kernel of the universal derivation
`D R k : k → Ω[k⁄R]` is the Frobenius subfield `k ^ p`, for any base ring `R` whose image lies in
`k ^ p`. -/
theorem D_eq_zero_iff_mem_fieldRange_frobenius
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (x : k) :
    D R k x = 0 ↔ x ∈ (frobenius k p).fieldRange := by
  have h := mem_adjoin_fieldRange_frobenius_iff_D_mem_span hR (Empty.elim : Empty → k) (x := x)
  simp only [Set.range_eq_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot,
    Submodule.span_empty, Submodule.mem_bot] at h
  exact ⟨fun hx ↦ (h.mpr hx).elim fun c hc ↦ hc ▸ c.property,
    fun hx ↦ h.mp ⟨⟨x, hx⟩, rfl⟩⟩

/-- **Finiteness criterion for differentials**: without assuming `[k : k ^ p]` finite, `Ω[k⁄R]` is
finite-dimensional over `k` if and only if `k` is finite-dimensional over its Frobenius subfield
`k ^ p`, for any base ring `R` whose image lies in `k ^ p`. -/
theorem finiteDimensional_kaehlerDifferential_iff (p : ℕ) [Fact p.Prime] (R k : Type*)
    [CommRing R] [Field k] [ExpChar k p] [Algebra R k]
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    FiniteDimensional k Ω[k⁄R] ↔ FiniteDimensional (frobenius k p).fieldRange k := by
  obtain ⟨t, ht⟩ := exists_isPBasis p k
  rw [← ht.finite_iff_finiteDimensional]
  constructor
  · intro hfd
    have : Fintype t := FiniteDimensional.fintypeBasisIndex (ht.kaehlerBasis hR)
    exact Finite.of_fintype t
  · intro hfin
    have : Fintype t := Fintype.ofFinite t
    exact Module.Finite.of_basis (ht.kaehlerBasis hR)

/-- **Degree-dimension formula**: when a field `k` of prime characteristic `p` is finite-dimensional
over its Frobenius subfield `k ^ p`, `[k : k ^ p] = p ^ dim_k Ω[k⁄R]` for any base ring `R` whose
image lies in `k ^ p`. -/
theorem finrank_fieldRange_frobenius_eq_pow_finrank_kaehlerDifferential (p : ℕ) [Fact p.Prime]
    (R k : Type*) [CommRing R] [Field k] [ExpChar k p] [Algebra R k]
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange)
    [FiniteDimensional (frobenius k p).fieldRange k] :
    Module.finrank (frobenius k p).fieldRange k = p ^ Module.finrank k Ω[k⁄R] := by
  obtain ⟨t, ht⟩ := exists_isPBasis p k
  have hfin : Finite t := ht.finite_iff_finiteDimensional.mpr ‹_›
  have : Fintype t := Fintype.ofFinite t
  rw [ht.finrank_fieldRange_frobenius, Nat.card_eq_fintype_card,
    Module.finrank_eq_card_basis (ht.kaehlerBasis hR)]

/-- If `k` has degree at most `p ^ n` over `k ^ p`, then `Ω[k⁄R]` has dimension at most `n`, for any
base ring `R`. -/
theorem finrank_kaehlerDifferential_le_of_rank_le_pow (p : ℕ) [hp : Fact p.Prime] (R : Type*)
    {k : Type*} [CommRing R] [Field k] [ExpChar k p] [Algebra R k] {n : ℕ}
    (hrank : Module.rank (frobenius k p).fieldRange k ≤ (p ^ n : ℕ)) :
    Module.finrank k Ω[k⁄R] ≤ n := by
  -- `Ω[k⁄R]` is a quotient of `Ω[k⁄ℤ]`, to which the degree formula applies.
  have hZ (r : ℤ) : algebraMap ℤ k r ∈ (frobenius k p).fieldRange := by simp
  have : FiniteDimensional (frobenius k p).fieldRange k :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  have : FiniteDimensional k Ω[k⁄ℤ] :=
    (finiteDimensional_kaehlerDifferential_iff p ℤ k hZ).mpr this
  rw [← Module.finrank_eq_rank, Nat.cast_le,
    finrank_fieldRange_frobenius_eq_pow_finrank_kaehlerDifferential p ℤ k hZ] at hrank
  exact (LinearMap.finrank_le_finrank_of_surjective
    (KaehlerDifferential.map_surjective ℤ R k)).trans
      ((Nat.pow_le_pow_iff_right hp.out.one_lt).mp hrank)

/-- The base-`p` logarithm of the Frobenius degree equals the dimension of the field
differentials over any base mapping into `k ^ p`. For infinite degree both sides are zero
by the convention for `Module.finrank`. -/
theorem log_finrank_fieldRange_frobenius_eq_finrank_kaehlerDifferential (p : ℕ) [hp : Fact p.Prime]
    (R k : Type*) [CommRing R] [Field k] [ExpChar k p] [Algebra R k]
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    Nat.log p (Module.finrank (frobenius k p).fieldRange k) = Module.finrank k Ω[k⁄R] := by
  by_cases h : FiniteDimensional (frobenius k p).fieldRange k
  · rw [finrank_fieldRange_frobenius_eq_pow_finrank_kaehlerDifferential p R k hR,
      Nat.log_pow hp.out.one_lt]
  · have hΩ := mt (finiteDimensional_kaehlerDifferential_iff p R k hR).mp h
    rw [Module.finrank_of_not_finite h, Nat.log_zero_right, Module.finrank_of_not_finite hΩ]

/-- A field `k` of prime characteristic `p` has vanishing Kähler differentials `Ω[k⁄R]` if and
only if `k` is perfect, for any base ring `R` whose image lies in `k ^ p`. -/
theorem subsingleton_kaehlerDifferential_iff_perfectRing (p : ℕ) [Fact p.Prime] (R k : Type*)
    [CommRing R] [Field k] [ExpChar k p] [Algebra R k]
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    Subsingleton Ω[k⁄R] ↔ PerfectRing k p := by
  constructor
  · intro _
    refine PerfectRing.ofSurjective k p fun x ↦ ?_
    exact (D_eq_zero_iff_mem_fieldRange_frobenius hR x).mp (Subsingleton.elim _ _)
  · intro hperf
    have hb : IsPBasis p (Empty.elim : Empty → k) :=
      (isPBasis_empty_iff_perfectRing _).mpr hperf
    exact (hb.kaehlerBasis hR).repr.toEquiv.subsingleton

end KaehlerTheorems

section DualDerivation

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [ExpChar k p] {ι : Type*}

/-- The coordinate derivation `hb.coordDerivation j` equals the derivation dual to
`hb.kaehlerBasis` over the Frobenius subfield `k ^ p`. -/
theorem IsPBasis.coordDerivation_eq_dualDerivation {b : ι → k} (hb : IsPBasis p b) (j : ι) :
    hb.coordDerivation j =
      (hb.kaehlerBasis (fun c : (frobenius k p).fieldRange ↦ c.property)).dualDerivation j := by
  classical
  refine Derivation.ext_of_adjoin_fieldRange_frobenius_eq_top hb.adjoin_eq_top fun i ↦ ?_
  rw [(hb.kaehlerBasis fun c : (frobenius k p).fieldRange ↦
    c.property).dualDerivation_apply_of_kaehlerD_eq
      (fun m ↦ (hb.kaehlerBasis_apply (fun c ↦ c.property) m).symm)]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

end DualDerivation

/-- **The kernel of the universal derivation of a normal domain in characteristic `p`.** Over a
perfect ring `R` of prime characteristic `p`, an element of an integrally closed domain `A` is a
`p`-th power in `A` if and only if its differential in `Ω[A⁄R]` is zero. -/
theorem exists_pow_eq_iff_D_eq_zero (p : ℕ) [Fact p.Prime] {R A : Type*} [CommRing R] [CharP R p]
    [PerfectRing R p] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra R A] {x : A} :
    (∃ z : A, z ^ p = x) ↔ D R A x = 0 := by
  have : CharP A p := charP_of_ringHom_of_prime (algebraMap R A) p
  constructor
  · rintro ⟨z, rfl⟩
    exact (D R A).map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero A p) z
  · intro hx
    let F := FractionRing A
    have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective A F) p
    have hR (r : R) : algebraMap R F r ∈ (frobenius F p).fieldRange := by
      obtain ⟨s, rfl⟩ := surjective_frobenius R p r
      exact ⟨algebraMap R F s, by simp [frobenius_def]⟩
    have hxF : D R F (algebraMap A F x) = 0 := by
      rw [← KaehlerDifferential.map_D R R A F, hx, map_zero]
    obtain ⟨z, hz⟩ := (D_eq_zero_iff_mem_fieldRange_frobenius hR _).mp hxF
    rw [frobenius_def] at hz
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := A)
      (Fact.out : p.Prime).pos (hz ▸ isIntegral_algebraMap : IsIntegral A (z ^ p))
    exact ⟨w, IsFractionRing.injective A F (by rw [map_pow, hz])⟩

end TauCeti

end
