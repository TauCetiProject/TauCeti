/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.KoszulComplex.DegreeOne
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Flat.Fiber.FinitePresentation
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic
import TauCeti.RingTheory.Regular.Localization.Basic
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Local weak regularity of families whose only relations are the Koszul relations

Let `x = (x₁, …, xₙ)` be a family in a commutative ring `B` whose only relations are the Koszul
relations, that is `H₁(x; B) = 0`, and let `q` be a prime ideal of `B` which contains `x`. This file
proves that `x` is a weakly regular sequence on a neighbourhood `B[1/g]`, `g ∉ q`, in two cases:

* `B` is Noetherian (`TauCeti.exists_notMem_isWeaklyRegular_of_isNoetherianRing`);
* `B` is a flat algebra of finite presentation over a ring `A`, and `B ⧸ (x)` is flat over `A`
  (`TauCeti.exists_notMem_isWeaklyRegular_of_flat_quotient`). Neither ring has to be Noetherian.

The hypotheses of the second case are stable under every base change `A → T`, by
`TauCeti.koszulRelations_eq_ker_of_isPushout`. A weakly regular sequence satisfies the condition on
relations, so a weakly regular sequence with flat quotient in a flat algebra of finite presentation
stays weakly regular, near its zero locus, after every base change. For the first case only
`B ⧸ (x)` has to be flat over `A`, but the base change must be Noetherian. Without a finiteness
condition the base change of a regular sequence with flat quotient can fail to be regular near its
zero locus (Stacks, Tag 063Z).

In the second case, the fibre of `B` over the prime of `A` below `q` is Noetherian, and the
condition on relations passes to it since `B ⧸ (x)` is flat. So `x` is a regular sequence in the
local ring of the fibre at `q`, and in particular `x₁` is a nonzerodivisor there. By the slicing
lemma (`Ideal.exists_notMem_isSMulRegular_and_flat_quotient`), near `q` the element `x₁` is a
nonzerodivisor on `B` and `B ⧸ (x₁)` is flat over `A`. The proof continues with `(x₂, …, xₙ)` in
`B ⧸ (x₁)`.

## Main results

* `TauCeti.exists_notMem_isWeaklyRegular_of_isNoetherianRing`: the Noetherian case.
* `TauCeti.exists_notMem_isWeaklyRegular_of_flat_quotient`: the relative case.

## References

* [The Stacks Project, Lemma 15.31.7, Tag 09CC](https://stacks.math.columbia.edu/tag/09CC)
* [The Stacks Project, Lemma 31.23.4, Tag 063U](https://stacks.math.columbia.edu/tag/063U)
* [The Stacks Project, Section 110.15, Tag 063Z](https://stacks.math.columbia.edu/tag/063Z)
-/

public section

open RingTheory.Sequence TensorProduct

namespace TauCeti

universe u v w

variable {n : ℕ}

/-- In a Noetherian ring, a family in a prime `q` whose only relations are the Koszul relations is
weakly regular in the localization at `q`. -/
private theorem isWeaklyRegular_map_atPrime {B : Type*} [CommRing B] [IsNoetherianRing B]
    {x : Fin n → B} (hx : koszulRelations (Fintype.linearCombination B x) =
      LinearMap.ker (Fintype.linearCombination B x))
    (q : Ideal B) [q.IsPrime] (hq : ∀ i, x i ∈ q) :
    IsWeaklyRegular (Localization.AtPrime q)
      ((List.ofFn x).map (algebraMap B (Localization.AtPrime q))) := by
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  rw [List.map_ofFn]
  refine isWeaklyRegular_of_koszulRelations_eq_ker (fun i ↦ ?_)
    (koszulRelations_eq_ker_of_flat (Localization.AtPrime q) hx)
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).mpr (hq i)

/-- **Local weak regularity in a Noetherian ring.** Let `x` be a finite family in a Noetherian ring
`B` whose only relations are the Koszul relations, and let `q` be a prime of `B` containing `x`.
Then there is `g ∉ q` such that `x` is weakly regular in `B[1/g]`, and more generally in every flat
`B`-algebra in which `g` is invertible. -/
theorem exists_notMem_isWeaklyRegular_of_isNoetherianRing {B : Type*} [CommRing B]
    [IsNoetherianRing B] {x : Fin n → B}
    (hx : koszulRelations (Fintype.linearCombination B x) =
      LinearMap.ker (Fintype.linearCombination B x))
    (q : Ideal B) [q.IsPrime] (hq : ∀ i, x i ∈ q) :
    ∃ g ∉ q, ∀ (E : Type w) [CommRing E] [Algebra B E] [Module.Flat B E],
      IsUnit (algebraMap B E g) → IsWeaklyRegular E ((List.ofFn x).map (algebraMap B E)) := by
  obtain ⟨g, hg, h⟩ :=
    (isWeaklyRegular_map_atPrime hx q hq).exists_mem_of_isLocalization q.primeCompl
  exact ⟨g, hg, fun E _ _ _ hE ↦ IsWeaklyRegular.map_of_isLocalization_away
    (h (.powers g) (Localization.Away g) (IsLocalization.Away.algebraMap_isUnit g)) hE⟩

/-- The first member of a family with flat quotient whose only relations are the Koszul relations is
a nonzerodivisor on the local rings of the fibres at the points of the zero locus. -/
private theorem isSMulRegular_fiber_of_flat_quotient {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] {x : Fin (n + 1) → B}
    [Module.Flat A (B ⧸ Ideal.span (Set.range x))]
    (hx : koszulRelations (Fintype.linearCombination B x) =
      LinearMap.ker (Fintype.linearCombination B x))
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p] (hq : ∀ i, x i ∈ q) :
    IsSMulRegular (Localization.AtPrime q ⧸ p.map (algebraMap A (Localization.AtPrime q)))
      (algebraMap B (Localization.AtPrime q) (x 0)) := by
  obtain ⟨Q, _, rfl⟩ := p.exists_isPrime_comap_includeRight_eq q
  refine (Ideal.Fiber.isSMulRegular_algebraMap_one_tmul_iff p Q (x 0)).mp ?_
  let _ : Algebra B (p.Fiber B) := Algebra.TensorProduct.rightAlgebra
  have : IsNoetherianRing (p.Fiber B) := Algebra.FiniteType.isNoetherianRing p.ResidueField _
  have h := isWeaklyRegular_map_atPrime
    (koszulRelations_eq_ker_of_isPushout A p.ResidueField (B' := p.Fiber B) hx) Q hq
  rw [List.ofFn_succ, List.map_cons, isWeaklyRegular_cons_iff] at h
  exact h.1

/-- Flatness of the quotient by a family passes to the quotient of a flat extension `C` of `B`,
taken first by the head of the family and then by its tail. -/
private theorem flat_quotient_quotient {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {x : Fin (n + 1) → B} [Module.Flat A (B ⧸ Ideal.span (Set.range x))] (C : Type*) [CommRing C]
    [Algebra A C] [Algebra B C] [IsScalarTower A B C] [Module.Flat B C] {y : Fin (n + 1) → C}
    (hy : y = algebraMap B C ∘ x) :
    Module.Flat A ((C ⧸ Ideal.span {y 0}) ⧸
      Ideal.span (Set.range fun i : Fin n ↦ Ideal.Quotient.mk (Ideal.span {y 0}) (y i.succ))) := by
  -- This is `C ⧸ (x)`, the base change of the flat `A`-algebra `B ⧸ (x)` along the flat `B → C`.
  subst hy
  let J := Ideal.span (Set.range x)
  have : Module.Flat (B ⧸ J) (C ⧸ J.map (algebraMap B C)) :=
    .isBaseChange B (B ⧸ J) C _ (quotient_map_isPushout C J).symm.out
  have : IsScalarTower A (B ⧸ J) (C ⧸ J.map (algebraMap B C)) :=
    .of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A B (B ⧸ J), IsScalarTower.algebraMap_apply A C (C ⧸ _),
        IsScalarTower.algebraMap_apply A B C]
      rfl
  have : Module.Flat A (C ⧸ J.map (algebraMap B C)) := .trans A (B ⧸ J) _
  let y : Fin (n + 1) → C := algebraMap B C ∘ x
  let K := Ideal.span (Set.range fun i : Fin n ↦ y i.succ)
  have h₁ : Ideal.span (Set.range fun i : Fin n ↦ Ideal.Quotient.mk (Ideal.span {y 0}) (y i.succ)) =
      K.map (Ideal.Quotient.mkₐ A (Ideal.span {y 0})) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have h₂ : Ideal.span {y 0} ⊔ K = J.map (algebraMap B C) := by
    rw [Ideal.map_span, ← Set.range_comp, ← Ideal.span_union, Set.singleton_union]
    exact congrArg Ideal.span (Fin.range_fin_succ y).symm
  exact .of_linearEquiv ((Ideal.quotientEquivAlgOfEq A h₁).trans <|
    (DoubleQuot.quotQuotEquivQuotSupₐ A (Ideal.span {y 0}) K).trans <|
      Ideal.quotientEquivAlgOfEq A h₂).toLinearEquiv

/-- Let `C` be the localization `B[1/g]`, in which `x₀` is a nonzerodivisor, and let `z g ^ k = c`
in `C` with `c ∈ B`. If `(x₁, …, xₙ)` is weakly regular in every flat algebra over `C ⧸ (x₀)` in
which `z` is invertible, then `(x₀, …, xₙ)` is weakly regular in every flat `B`-algebra `E` in which
`g` and `c` are invertible. -/
private theorem isWeaklyRegular_map_of_quotient {B C : Type*} [CommRing B] [CommRing C]
    [Algebra B C] {x : Fin (n + 1) → B} {g c : B} [IsLocalization.Away g C] {z : C} {k : ℕ}
    (hreg : IsSMulRegular C (algebraMap B C (x 0)))
    (hc : z * algebraMap B C g ^ k = algebraMap B C c)
    (h : ∀ (F : Type w) [CommRing F] [Algebra (C ⧸ Ideal.span {algebraMap B C (x 0)}) F]
      [Module.Flat (C ⧸ Ideal.span {algebraMap B C (x 0)}) F],
      IsUnit (algebraMap (C ⧸ Ideal.span {algebraMap B C (x 0)}) F (Ideal.Quotient.mk _ z)) →
        IsWeaklyRegular F ((List.ofFn fun i : Fin n ↦ Ideal.Quotient.mk
          (Ideal.span {algebraMap B C (x 0)}) (algebraMap B C (x i.succ))).map (algebraMap _ F)))
    {E : Type w} [CommRing E] [Algebra B E] [Module.Flat B E]
    (hE : IsUnit (algebraMap B E g) ∧ IsUnit (algebraMap B E c)) :
    IsWeaklyRegular E ((List.ofFn x).map (algebraMap B E)) := by
  let I : Ideal C := Ideal.span {algebraMap B C (x 0)}
  let _ : Algebra C E := (IsLocalization.Away.lift g hE.1).toAlgebra
  have : IsScalarTower B C E :=
    .of_algebraMap_eq fun b ↦ (IsLocalization.Away.lift_eq g hE.1 b).symm
  have : Module.Flat C E :=
    (Module.flat_iff_of_isLocalization C (.powers g) E).mpr inferInstance
  have : Module.Flat (C ⧸ I) (E ⧸ I.map (algebraMap C E)) :=
    .isBaseChange C (C ⧸ I) E _ (quotient_map_isPushout E I).symm.out
  have hy (i) : algebraMap C E (algebraMap B C (x i)) = algebraMap B E (x i) :=
    (IsScalarTower.algebraMap_apply B C E (x i)).symm
  have hI : Ideal.span {algebraMap B E (x 0)} = I.map (algebraMap C E) := by
    rw [Ideal.map_span, Set.image_singleton, hy]
  have hz : IsUnit (algebraMap C E z) := by
    refine isUnit_of_mul_isUnit_left (y := algebraMap B E g ^ k) ?_
    rw [IsScalarTower.algebraMap_apply B C E g, ← map_pow, ← map_mul, hc,
      ← IsScalarTower.algebraMap_apply]
    exact hE.2
  rw [List.ofFn_succ, List.map_cons, isWeaklyRegular_cons_iff_isWeaklyRegular_quotient, hI]
  refine ⟨hy 0 ▸ hreg.of_flat, ?_⟩
  have h' := h (E ⧸ I.map (algebraMap C E)) (hz.map (Ideal.Quotient.mk (I.map (algebraMap C E))))
  rw [List.map_ofFn] at h'
  rw [List.map_ofFn, List.map_ofFn]
  convert h' using 2
  ext i
  exact congrArg (Ideal.Quotient.mk (I.map (algebraMap C E))) (hy i.succ).symm

/-- **Local weak regularity in a flat family.** Let `B` be a flat algebra of finite presentation
over `A`, let `x` be a finite family in `B` whose only relations are the Koszul relations, with
`B ⧸ (x)` flat over `A`, and let `q` be a prime of `B` containing `x`. Then there is `g ∉ q` such
that `x` is weakly regular in `B[1/g]`, and more generally in every flat `B`-algebra in which `g` is
invertible. No ring is assumed Noetherian. -/
theorem exists_notMem_isWeaklyRegular_of_flat_quotient {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] [Module.Flat A B] [Algebra.FinitePresentation A B] {x : Fin n → B}
    [Module.Flat A (B ⧸ Ideal.span (Set.range x))]
    (hx : koszulRelations (Fintype.linearCombination B x) =
      LinearMap.ker (Fintype.linearCombination B x))
    (q : Ideal B) [q.IsPrime] (hq : ∀ i, x i ∈ q) :
    ∃ g ∉ q, ∀ (E : Type w) [CommRing E] [Algebra B E] [Module.Flat B E],
      IsUnit (algebraMap B E g) → IsWeaklyRegular E ((List.ofFn x).map (algebraMap B E)) := by
  induction n generalizing B with
  | zero => exact ⟨1, q.one_notMem, by simp⟩
  | succ n ih =>
    -- Slice by the first element: on `C = B[1/g₁]` it is a nonzerodivisor with flat quotient `D`.
    have : q.LiesOver (q.comap (algebraMap A B)) := ⟨rfl⟩
    obtain ⟨g₁, hg₁, hreg, hflat⟩ := q.exists_notMem_isSMulRegular_and_flat_quotient (x 0)
      (isSMulRegular_fiber_of_flat_quotient hx (q.comap (algebraMap A B)) q hq)
    let C := Localization.Away g₁
    let y : Fin (n + 1) → C := algebraMap B C ∘ x
    let I := Ideal.span {y 0}
    let D := C ⧸ I
    have : Algebra.FinitePresentation B C := IsLocalization.Away.finitePresentation g₁
    have : Algebra.FinitePresentation A C := .trans A B C
    have : Algebra.FinitePresentation A D := .quotient (Submodule.fg_span_singleton (y 0))
    have : Module.Flat A D := hflat
    have := flat_quotient_quotient (A := A) (x := x) C (y := y) rfl
    -- The prime `qD` of `D` corresponding to `q`.
    have hdisj : Disjoint (Submonoid.powers g₁ : Set B) q :=
      (Ideal.disjoint_powers_iff_notMem_of_isPrime g₁).mpr hg₁
    let qC := q.map (algebraMap B C)
    have : qC.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers g₁) C q ‹_› hdisj
    have hyq (i) : y i ∈ qC := Ideal.mem_map_of_mem _ (hq i)
    have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ qC := by
      rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]
      exact hyq 0
    let qD := qC.map (Ideal.Quotient.mk I)
    have : qD.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    obtain ⟨g₂, hg₂, h₂⟩ := ih (B := D)
      (koszulRelations_quotient_eq_ker (koszulRelations_eq_ker_of_flat C hx)) qD
      fun i ↦ Ideal.mem_map_of_mem _ (hyq i.succ)
    -- Lift `g₂` to an element `c` of `B`, up to a power of `g₁`.
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective g₂
    obtain ⟨k, c, hc⟩ := IsLocalization.Away.surj g₁ z
    have hcq : c ∉ q := fun h ↦ by
      have hz : z * algebraMap B C g₁ ^ k ∈ qC := hc ▸ Ideal.mem_map_of_mem _ h
      refine hg₂ (Ideal.mem_map_of_mem _
        ((Ideal.IsPrime.mem_or_mem ‹_› hz).resolve_right fun h ↦ ?_))
      exact Ideal.IsPrime.ne_top ‹qC.IsPrime› (Ideal.eq_top_of_isUnit_mem _ h
        ((IsLocalization.Away.algebraMap_isUnit g₁).pow k))
    exact ⟨g₁ * c, Ideal.IsPrime.mul_notMem ‹_› hg₁ hcq, fun E _ _ _ hE ↦
      isWeaklyRegular_map_of_quotient hreg hc h₂ (by rwa [map_mul, IsUnit.mul_iff] at hE)⟩

end TauCeti
