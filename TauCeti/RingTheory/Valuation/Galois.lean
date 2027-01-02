/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.Integers
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Conjugacy of the extensions of a valuation subring

Let `L / K` be a field extension and `G` a finite group acting on `L` by automorphisms fixing `K`,
whose fixed field is purely inseparable over `K`. This file shows that `G` acts transitively on
the valuation subrings of `L` lying over a given valuation subring `O` of `K`: two valuation
subrings `A` and `B` of `L` with `A ∩ K = B ∩ K` satisfy `g • A = B` for some `g ∈ G`. No
assumption is made on the rank of the valuations or on the order of `G`.

The two standard instances of the hypothesis are a finite Galois group (the fixed field is `K`)
and the automorphism group `Gal(L/K)` of a normal extension, when finite: its fixed field is the
relative perfect closure `perfectClosure K L` (`TauCeti.mem_perfectClosure_iff_fixed`). Along a
purely inseparable extension a valuation subring extends uniquely
(`ValuationSubring.comap_injective_of_isPurelyInseparable`), so `O` has a unique extension to the
fixed field, and the extensions of `O` to `L` all lie over it and are permuted transitively by `G`.

## Method

Suppose `B` is not conjugate to `A`. The finitely many conjugates of `A` and of `B` all lie over
`O`, and `L / K` is algebraic, so `ValuationSubring.exists_valuation_eq_one_and_lt_one` gives an
element `x` that is a unit of every conjugate of `A` and a nonunit of every conjugate of `B`. Its
orbit product `N = ∏_{g ∈ G} g • x` is `G`-invariant, so a `p`-power `N ^ q` lies in `K`. Then
`N ^ q` is a unit of `A`, while it is a nonunit of `B`; these two conditions on an element of `K`
depend only on `O = A ∩ K = B ∩ K`, a contradiction.

## Main results

* `ValuationSubring.exists_smul_eq_of_comap_eq` and
  `ValuationSubring.comap_eq_comap_iff_exists_smul_eq`: **the extensions of a valuation subring
  are conjugate** under a finite group whose fixed field is purely inseparable over `K`.
* `ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq`: the case of a normal extension with
  finite automorphism group.
* `ValuationSubring.valuation_algEquiv_of_smul_eq`: an automorphism of an algebraic extension that
  preserves a valuation ring preserves its valuation.
* `ValuationSubring.exists_forall_valuation_algEquiv_le`: if `L / K` has finitely many
  automorphisms and the value group is archimedean, there is a unit `e` of `A` such that every
  `x ∈ L` has a multiple `e ^ N x` whose value is the largest among its conjugates.
* `Valuation.exists_bijective_comap_eq_of_decompositionGroup_eq_bot`: in that case, if an extension
  `w` of a valuation has trivial decomposition group, the extensions are the `w ∘ σ`, each once.

## References

* D. Hansen, *Quotients of adic spaces by finite groups*, Math. Res. Lett. 28 (2021), proof of
  Theorem 3.1, Step 1.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §3.2,
  for the conjugacy of the extensions of a valuation to a normal extension.
* `ValuationSubring.exists_forall_valuation_algEquiv_le` and its proof are adapted from Tau Ceti
  pull request #75534 by roy7.
-/

public section

open scoped Pointwise

namespace ValuationSubring

variable {K L G : Type*} [Field K] [Field L] [Algebra K L] [Group G] [MulSemiringAction G L]
  [SMulCommClass G K L] [Finite G]

/-- **Separating two orbits of extensions.** If no conjugate of `A` is a conjugate of `B`, and
`A` and `B` restrict to the same valuation subring of `K`, then some element of `L` is a unit of
every conjugate of `A` and a nonunit of every conjugate of `B`. -/
private theorem exists_forall_valuation_smul_eq_one_and_mem_nonunits [Algebra.IsAlgebraic K L]
    {A B : ValuationSubring L} (h : A.comap (algebraMap K L) = B.comap (algebraMap K L))
    (hdisj : ∀ g g' : G, g • A ≠ g' • B) :
    ∃ x : L, (∀ g : G, (g • A).valuation x = 1) ∧ ∀ g : G, x ∈ (g • B).nonunits := by
  classical
  cases nonempty_fintype G
  set SA : Finset (ValuationSubring L) := Finset.univ.image fun g : G ↦ g • A
  set SB : Finset (ValuationSubring L) := Finset.univ.image fun g : G ↦ g • B
  have hS (C) (hC : C ∈ SA ∪ SB) : C.comap (algebraMap K L) = A.comap (algebraMap K L) := by
    rcases Finset.mem_union.mp hC with hC | hC <;> obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hC <;>
      simp only [comap_algebraMap_pointwise_smul, h]
  -- `e C` is a unit of `C` and a nonunit of the other conjugates; sum it over the orbit of `A`
  obtain ⟨e, he⟩ := exists_valuation_eq_one_and_lt_one _ (SA ∪ SB) hS
  have hA (g : G) : g • A ∈ SA := Finset.mem_image_of_mem _ (Finset.mem_univ g)
  have hB (g : G) : g • B ∈ SB := Finset.mem_image_of_mem _ (Finset.mem_univ g)
  refine ⟨∑ C ∈ SA, e C, fun g ↦ ?_, fun g ↦ ?_⟩
  · have he₁ := (he _ (Finset.mem_union_left _ (hA g))).1
    have hrest : ∑ C ∈ SA.erase (g • A), e C ∈ (g • A).nonunits :=
      sum_mem fun C hC ↦ (mem_nonunits_iff _).mpr <| (he C (Finset.mem_union_left _
        (Finset.mem_of_mem_erase hC))).2 _ (Finset.mem_union_left _ (hA g))
        (Finset.ne_of_mem_erase hC).symm
    rw [← Finset.add_sum_erase _ _ (hA g), Valuation.map_add_eq_of_lt_left _
      (he₁.symm ▸ (mem_nonunits_iff _).mp hrest), he₁]
  · refine sum_mem fun C hC ↦ (mem_nonunits_iff _).mpr <|
      (he C (Finset.mem_union_left _ hC)).2 _ (Finset.mem_union_right _ (hB g)) ?_
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hC
    exact (hdisj g' g).symm

/-- **The extensions of a valuation subring are conjugate.** Let `G` be a finite group acting on
`L` by automorphisms fixing `K`, whose fixed field is purely inseparable over `K` (for instance a
finite Galois group, whose fixed field is `K`). If two valuation subrings `A` and `B` of `L` have
the same restriction to `K`, then `g • A = B` for some `g ∈ G`. -/
theorem exists_smul_eq_of_comap_eq
    (hG : FixedPoints.intermediateField (F := K) G ≤ perfectClosure K L)
    {A B : ValuationSubring L} (h : A.comap (algebraMap K L) = B.comap (algebraMap K L)) :
    ∃ g : G, g • A = B := by
  classical
  cases nonempty_fintype G
  have := Algebra.IsAlgebraic.of_fixedPoints_le_perfectClosure hG
  by_contra! hne
  obtain ⟨x, hxA, hxB⟩ := exists_forall_valuation_smul_eq_one_and_mem_nonunits h
    fun g g' hgg' ↦ hne (g'⁻¹ * g) (by rw [mul_smul, hgg', inv_smul_smul])
  -- the orbit product of `x` is a unit of `A`, a nonunit of `B`, and has a `p`-power in `K`
  obtain ⟨n, a, ha⟩ := mem_perfectClosure_iff.mp
    (hG ((FixedPoints.mem_intermediateField_iff (F := K)).mpr (Finset.smul_prod_perm x)))
  have hNA : A.valuation (∏ g : G, g • x) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun g _ ↦ ?_
    have := (valuation_pointwise_smul_smul_eq_one_iff (g := g) (A := g⁻¹ • A)).mpr (hxA g⁻¹)
    rwa [smul_inv_smul] at this
  have hNB : B.valuation (∏ g : G, g • x) < 1 := by
    have hx1 := hxB 1
    rw [one_smul] at hx1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), map_mul, one_smul, map_prod]
    refine mul_lt_one_of_lt_of_le ((mem_nonunits_iff _).mp hx1)
      (Finset.prod_le_one fun g _ ↦ (B.valuation_le_one_iff _).mpr ?_)
    exact mem_inv_pointwise_smul_iff.mp (nonunits_subset (hxB g⁻¹))
  -- so `a` is a unit of `A ∩ K` and a nonunit of `B ∩ K`, which are the same valuation subring
  have hq : ringExpChar K ^ n ≠ 0 := pow_ne_zero _ (expChar_ne_zero K _)
  have haB : a ∈ (B.comap (algebraMap K L)).nonunits := by
    rw [mem_nonunits_comap, ha, mem_nonunits_iff, map_pow]
    exact pow_lt_one₀ zero_le hNB hq
  rw [← h, mem_nonunits_comap, ha, mem_nonunits_iff, map_pow, hNA, one_pow] at haB
  exact lt_irrefl _ haB

/-- **The extensions of a valuation subring form one orbit.** Under a finite group whose fixed
field is purely inseparable over `K`, two valuation subrings of `L` have the same restriction to
`K` exactly when they are conjugate. -/
theorem comap_eq_comap_iff_exists_smul_eq
    (hG : FixedPoints.intermediateField (F := K) G ≤ perfectClosure K L)
    {A B : ValuationSubring L} :
    A.comap (algebraMap K L) = B.comap (algebraMap K L) ↔ ∃ g : G, g • A = B :=
  ⟨exists_smul_eq_of_comap_eq hG, fun ⟨g, hg⟩ ↦ hg ▸ (comap_algebraMap_pointwise_smul g A).symm⟩

omit [Group G] [MulSemiringAction G L] [SMulCommClass G K L] [Finite G] in
/-- **The extensions of a valuation subring to a normal extension are conjugate.** If `L / K` is
normal with finitely many automorphisms, two valuation subrings of `L` with the same restriction
to `K` are conjugate under `Gal(L/K)`. -/
theorem exists_algEquiv_smul_eq_of_comap_eq [Normal K L] [Finite Gal(L/K)]
    {A B : ValuationSubring L} (h : A.comap (algebraMap K L) = B.comap (algebraMap K L)) :
    ∃ σ : Gal(L/K), σ • A = B :=
  exists_smul_eq_of_comap_eq (G := Gal(L/K))
    (fun _ hx ↦ TauCeti.mem_perfectClosure_iff_fixed.mpr fun σ ↦ hx σ) h

section Algebraic

variable {E L : Type*} [Field E] [Field L] [Algebra E L]

/-- An automorphism of an algebraic extension that preserves a valuation ring preserves its
valuation. -/
theorem valuation_algEquiv_of_smul_eq [Algebra.IsAlgebraic E L] {A : ValuationSubring L}
    {σ : L ≃ₐ[E] L} (hσ : σ • A = A) (x : L) : A.valuation (σ x) = A.valuation x :=
  DFunLike.congr_fun (Valuation.comap_algEquiv_eq_of_isEquiv (w := A.valuation) (σ := σ)
    fun x y ↦ A.valuation_apply_le_apply_iff_of_mem_decompositionSubgroup
      (MulAction.mem_stabilizer_iff.2 hσ) x y) x

/-- The case of `ValuationSubring.exists_forall_valuation_algEquiv_le` where `L / E` is finite. -/
private theorem exists_forall_valuation_algEquiv_le_of_finiteDimensional [FiniteDimensional E L]
    (A : ValuationSubring L) [MulArchimedean A.ValueGroup] :
    ∃ e : L, A.valuation e = 1 ∧ (∀ σ : L ≃ₐ[E] L, A.valuation (σ e) ≤ 1) ∧
      ∀ x : L, ∃ N : ℕ, ∀ σ : L ≃ₐ[E] L,
        A.valuation (σ (e ^ N * x)) ≤ A.valuation (e ^ N * x) := by
  classical
  obtain ⟨e, he⟩ := exists_valuation_eq_one_and_lt_one (A.comap (algebraMap E L))
    (Finset.univ.image fun σ : L ≃ₐ[E] L ↦ σ • A) (by simp)
  have hmem (σ : L ≃ₐ[E] L) : σ • A ∈ Finset.univ.image fun σ : L ≃ₐ[E] L ↦ σ • A :=
    Finset.mem_image_of_mem _ (Finset.mem_univ σ)
  have hA : A ∈ Finset.univ.image fun σ : L ≃ₐ[E] L ↦ σ • A :=
    Finset.mem_image.2 ⟨1, Finset.mem_univ _, one_smul (L ≃ₐ[E] L) A⟩
  obtain ⟨he1, he2⟩ := he A hA
  have hinv (σ : L ≃ₐ[E] L) : σ • σ⁻¹ • A = A := smul_inv_smul σ A
  have hlt (σ : L ≃ₐ[E] L) (hσ : σ • A ≠ A) : A.valuation (σ (e A)) < 1 := by
    have h := he2 _ (hmem σ⁻¹) fun h : σ⁻¹ • A = A ↦ hσ ((congrArg (σ • ·) h).symm.trans (hinv σ))
    rw [← mem_nonunits_iff] at h ⊢
    rw [← smul_mem_nonunits_pointwise_smul_iff (g := σ), hinv] at h
    exact h
  refine ⟨e A, he1, fun σ ↦ ?_, fun x ↦ ?_⟩
  · by_cases hσ : σ • A = A
    · rw [valuation_algEquiv_of_smul_eq hσ, he1]
    · exact (hlt σ hσ).le
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  have hx0 : A.valuation x ≠ 0 := (A.valuation).ne_zero_iff.2 hx
  have h (σ : L ≃ₐ[E] L) : ∀ᶠ N : ℕ in Filter.atTop,
      A.valuation (σ (e A ^ N * x)) ≤ A.valuation (e A ^ N * x) := by
    by_cases hσ : σ • A = A
    · exact .of_forall fun N ↦ (valuation_algEquiv_of_smul_eq hσ _).le
    · filter_upwards [A.valuation.eventually_pow_mul_mem_integer (hlt σ hσ) (σ x / x)] with N hN
      rw [Valuation.mem_integer_iff, ← mul_div_assoc, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hx0)]
        at hN
      rw [map_mul A.valuation, map_pow A.valuation, he1, one_pow, one_mul, map_mul σ, map_pow σ]
      exact hN
  exact (Filter.eventually_all.2 h).exists

/-- **Elements that are largest at a given place.** Let `L / E` be a field extension with finitely
many automorphisms, and let `A` be a valuation ring of `L` with archimedean value group. There is a
unit `e` of `A`, with `σ e ∈ A` for all automorphisms `σ` of `L / E`, such that every `x ∈ L` has a
multiple `y = e ^ N x` with `w (σ y) ≤ w y` for all `σ`. -/
theorem exists_forall_valuation_algEquiv_le [Finite Gal(L/E)] (A : ValuationSubring L)
    [MulArchimedean A.ValueGroup] :
    ∃ e : L, A.valuation e = 1 ∧ (∀ σ : L ≃ₐ[E] L, A.valuation (σ e) ≤ 1) ∧
      ∀ x : L, ∃ N : ℕ, ∀ σ : L ≃ₐ[E] L,
        A.valuation (σ (e ^ N * x)) ≤ A.valuation (e ^ N * x) := by
  -- The field `L` is finite over the fixed field `K` of its automorphisms over `E`.
  let K := FixedPoints.subfield Gal(L/E) L
  obtain ⟨e, he, h1, h2⟩ := A.exists_forall_valuation_algEquiv_le_of_finiteDimensional (E := K)
  let τ (σ : L ≃ₐ[E] L) : L ≃ₐ[K] L :=
    AlgEquiv.ofCommutes (σ : L ≃+* L) fun x ↦ x.property σ
  exact ⟨e, he, fun σ ↦ h1 (τ σ), fun x ↦ (h2 x).imp fun N hN σ ↦ hN (τ σ)⟩

end Algebraic

end ValuationSubring

/-- **The extensions of a valuation with trivial decomposition group.** Let `L / K` be normal with
finite automorphism group. Let `w i` be surjective extensions of `v` to `L`, with values in a group
with zero whose unit group is cyclic, for instance `ℤᵐ⁰`, such that every valuation subring of `L`
over that of `v` is the valuation subring of exactly one `w i`. If the decomposition group of `w j`
is trivial, then `σ ↦ w j ∘ σ` is a bijection from `Gal(L/K)` onto the family `w`. -/
theorem Valuation.exists_bijective_comap_eq_of_decompositionGroup_eq_bot {K L Γ₀ Δ₀ ι : Type*}
    [Field K] [Field L] [Algebra K L] [Normal K L] [Finite Gal(L/K)]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Δ₀] [IsCyclic Δ₀ˣ]
    (v : Valuation K Γ₀) (w : ι → Valuation L Δ₀) [∀ i, v.HasExtension (w i)]
    (hw : ∀ A : ValuationSubring L, A.comap (algebraMap K L) = v.valuationSubring →
      ∃! i, (w i).valuationSubring = A)
    (hws : ∀ i, Function.Surjective (w i)) {j : ι}
    (hj : (w j).valuationSubring.decompositionGroup Gal(L/K) = ⊥) :
    ∃ f : Gal(L/K) → ι, Function.Bijective f ∧
      ∀ σ : Gal(L/K), (w j).comap (σ : L →+* L) = w (f σ) := by
  have hcomap (i : ι) := HasExtension.comap_valuationSubring_eq v (w i)
  have hsub (σ : Gal(L/K)) :
      ((w j).comap (σ : L →+* L)).valuationSubring = σ⁻¹ • (w j).valuationSubring := by
    ext y
    simp [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  have hσ (σ : Gal(L/K)) : ∃ i, (w j).comap (σ : L →+* L) = w i := by
    obtain ⟨i, hi, -⟩ := hw (σ⁻¹ • (w j).valuationSubring) (by
      rw [ValuationSubring.comap_algebraMap_pointwise_smul, hcomap])
    refine ⟨i, eq_of_isEquiv_of_surjective ((hws j).comp σ.surjective) (hws i) ?_⟩
    rw [isEquiv_iff_valuationSubring, hsub, hi]
  choose f hf using hσ
  refine ⟨f, ⟨?_, ?_⟩, hf⟩
  · intro σ τ hστ
    have he : (w j).comap (σ : L →+* L) = (w j).comap (τ : L →+* L) := by rw [hf, hf, hστ]
    exact eq_of_decompositionGroup_eq_bot_of_isEquiv_comap hj
      (.of_eq (Valuation.ext fun y ↦ by simpa using DFunLike.congr_fun he y))
  · intro i
    obtain ⟨σ, hσ⟩ := ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq
      ((hcomap j).trans (hcomap i).symm)
    refine ⟨σ⁻¹, (hw _ (hcomap i)).unique ?_ rfl⟩
    rw [← hf, hsub, inv_inv, hσ]
