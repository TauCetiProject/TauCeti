/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.AdicCompletion.AlgHom
import Mathlib.RingTheory.Regular.Category
import TauCeti.LinearAlgebra.Quotient.BoundedTorsion
import TauCeti.RingTheory.AdicCompletion.Exactness
import TauCeti.RingTheory.AdicCompletion.Extended
import TauCeti.RingTheory.AdicCompletion.Map
import TauCeti.RingTheory.AdicCompletion.Quotient

/-!
# Regular sequences and principal-adic completion under bounded torsion

Let `a` be an element of a commutative ring `R`, let `M` be an `R`-module and write `M̂` for the
`(a)`-adic completion of `M`. Classical completion is not exact in general, but it is exact on a
short exact sequence whose last term has bounded `a`-power torsion
(`AdicCompletion.map_span_singleton_exact_of_bounded_torsion`). Applied to
`M → M → M ⧸ x M`, multiplication by `x` followed by the projection, this shows:

* if `M ⧸ x M` has bounded `a`-power torsion, then `M̂ ⧸ x M̂ ≃ (M ⧸ x M)^`
  (`AdicCompletion.quotSMulTopEquiv`);
* if moreover `x` is regular on `M`, then `x` is regular on `M̂`
  (`IsSMulRegular.adicCompletion_of_bounded_torsion`).

Iterating along a list `rs = [r₁, …, rₙ]`, assume that each quotient `M ⧸ (r₁, …, rᵢ) M` with
`1 ≤ i ≤ n` has bounded `a`-power torsion. Then completion commutes with the quotient by the whole
sequence, `M̂ ⧸ (r₁, …, rₙ) M̂ ≃ (M ⧸ (r₁, …, rₙ) M)^` (`AdicCompletion.quotOfListSMulTopEquiv`),
and if `rs` is weakly regular on `M` then it is weakly regular on `M̂`
(`RingTheory.Sequence.IsWeaklyRegular.adicCompletion_of_bounded_torsion`). For `M = R` this says
that a weakly regular sequence of `R` stays weakly regular in the completed ring
(`RingTheory.Sequence.IsWeaklyRegular.map_algebraMap_adicCompletion_of_bounded_torsion`), and
that `R̂ ⧸ (r₁, …, rₙ) R̂ ≃ (R ⧸ (r₁, …, rₙ))^` as `R`-algebras
(`AdicCompletion.quotientOfListEquiv`), the bounded-torsion analogue of the Noetherian
`AdicCompletion.quotientEquiv`.
Neither Noetherianity nor finite generation is assumed; over a Noetherian ring every finite
module has bounded `a`-power torsion.

The bounded torsion of `M` itself is not needed. Only weak regularity is preserved: for
`R = ℤ`, `a = 2` and `rs = [3]`, the element `3` is regular on `ℤ` with `ℤ ⧸ 3` nonzero, but it
is a unit of the `2`-adic integers.

## References

* K. Česnavičius and P. Scholze, *Purity for flat cohomology*, Ann. of Math. (2) 199 (2024),
  Lemma 6.2.2.
-/

public section

open Pointwise RingTheory.Sequence

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {a x : R} {k : ℕ}

namespace AdicCompletion

/-- If `M ⧸ x M` has bounded `a`-power torsion, then the kernel of the completed projection
`M̂ → (M ⧸ x M)^` for the `(a)`-adic completion is `x M̂`. -/
theorem ker_map_mkQ_smul_top_of_bounded_torsion
    (htors : ∀ (n : ℕ) (y : QuotSMulTop x M), a ^ n • y = 0 → a ^ k • y = 0) :
    LinearMap.ker ((map (Ideal.span {a}) (x • ⊤ : Submodule R M).mkQ).restrictScalars R) =
      x • (⊤ : Submodule R (AdicCompletion (Ideal.span {a}) M)) := by
  have he := map_span_singleton_exact_of_bounded_torsion
    (LinearMap.exact_lsmul_mkQ_smul_top M x) (Submodule.mkQ_surjective _) htors
  ext y
  rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, he y,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

/-- If `M ⧸ x M` has bounded `a`-power torsion, then `(a)`-adic completion commutes with the
quotient by `x`: `M̂ ⧸ x M̂ ≃ (M ⧸ x M)^`. -/
noncomputable def quotSMulTopEquiv
    (htors : ∀ (n : ℕ) (y : QuotSMulTop x M), a ^ n • y = 0 → a ^ k • y = 0) :
    QuotSMulTop x (AdicCompletion (Ideal.span {a}) M) ≃ₗ[R]
      AdicCompletion (Ideal.span {a}) (QuotSMulTop x M) :=
  (Submodule.quotEquivOfEq _ _ (ker_map_mkQ_smul_top_of_bounded_torsion htors).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (map_surjective _ (Submodule.mkQ_surjective _)))

/-- The equivalence `M̂ ⧸ x M̂ ≃ (M ⧸ x M)^` is induced by the completed projection. -/
@[simp]
theorem quotSMulTopEquiv_mk
    (htors : ∀ (n : ℕ) (y : QuotSMulTop x M), a ^ n • y = 0 → a ^ k • y = 0)
    (y : AdicCompletion (Ideal.span {a}) M) :
    quotSMulTopEquiv htors (Submodule.Quotient.mk y) =
      map (Ideal.span {a}) (x • ⊤ : Submodule R M).mkQ y :=
  (rfl)

end AdicCompletion

open AdicCompletion

/-- **Regular elements survive principal-adic completion under bounded torsion.** If `x` is
regular on `M` and `M ⧸ x M` has bounded `a`-power torsion, then `x` is regular on the `(a)`-adic
completion of `M`. -/
theorem IsSMulRegular.adicCompletion_of_bounded_torsion (hx : IsSMulRegular M x)
    (htors : ∀ (n : ℕ) (y : QuotSMulTop x M), a ^ n • y = 0 → a ^ k • y = 0) :
    IsSMulRegular (AdicCompletion (Ideal.span {a}) M) x := by
  have h := map_span_singleton_injective_of_bounded_torsion (f := LinearMap.lsmul R M x) hx
    (LinearMap.exact_lsmul_mkQ_smul_top M x) htors
  intro y z hyz
  exact h (by simpa using hyz)

/-- Bounded torsion of the successive quotients of `M` by `r :: rs` gives bounded torsion of
`M ⧸ r M` and of the successive quotients of `M ⧸ r M` by `rs`. -/
private theorem bounded_torsion_cons {r : R} {rs : List R}
    (htors : ∀ i < (r :: rs).length, ∃ k, ∀ (n : ℕ)
      (y : M ⧸ (Ideal.ofList ((r :: rs).take (i + 1)) • ⊤ : Submodule R M)),
        a ^ n • y = 0 → a ^ k • y = 0) :
    (∃ k, ∀ (n : ℕ) (y : QuotSMulTop r M), a ^ n • y = 0 → a ^ k • y = 0) ∧
      ∀ i < rs.length, ∃ k, ∀ (n : ℕ)
        (y : QuotSMulTop r M ⧸ (Ideal.ofList (rs.take (i + 1)) • ⊤ :
          Submodule R (QuotSMulTop r M))), a ^ n • y = 0 → a ^ k • y = 0 := by
  -- bounded torsion transfers along linear equivalences
  have transfer {P Q : Type _} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
      (e : P ≃ₗ[R] Q) (h : ∃ k, ∀ (n : ℕ) (y : P), a ^ n • y = 0 → a ^ k • y = 0) :
      ∃ k, ∀ (n : ℕ) (y : Q), a ^ n • y = 0 → a ^ k • y = 0 :=
    h.imp fun _ hk n _ ↦ e.pow_smul_eq_zero_of_bounded_torsion (hk n)
  refine ⟨?_, fun i hi ↦ ?_⟩
  · refine transfer (Submodule.quotEquivOfEq _ _ ?_) (htors 0 (by simp))
    rw [List.take_succ_cons, List.take_zero, Ideal.ofList_singleton,
      Submodule.ideal_span_singleton_smul]
  · have h := htors (i + 1) (by simpa using hi)
    rw [List.take_succ_cons] at h
    exact transfer
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r (rs.take (i + 1))) h

namespace AdicCompletion

/-- **Completion commutes with the quotient by a sequence under bounded torsion.** If each
quotient `M ⧸ (r₁, …, rᵢ) M`, `1 ≤ i ≤ n`, has bounded `a`-power torsion, then the kernel of the
completed projection `M̂ → (M ⧸ (r₁, …, rₙ) M)^` for the `(a)`-adic completion is
`(r₁, …, rₙ) M̂`. No regularity of the sequence is needed. -/
theorem ker_map_mkQ_ofList_smul_top_of_bounded_torsion {rs : List R}
    (htors : ∀ i < rs.length, ∃ k, ∀ (n : ℕ)
      (y : M ⧸ (Ideal.ofList (rs.take (i + 1)) • ⊤ : Submodule R M)),
        a ^ n • y = 0 → a ^ k • y = 0) :
    LinearMap.ker ((map (Ideal.span {a})
        (Ideal.ofList rs • ⊤ : Submodule R M).mkQ).restrictScalars R) =
      Ideal.ofList rs • (⊤ : Submodule R (AdicCompletion (Ideal.span {a}) M)) := by
  induction rs generalizing M with
  | nil =>
    have hbij : Function.Bijective (Ideal.ofList ([] : List R) • ⊤ : Submodule R M).mkQ :=
      ⟨by simp [← LinearMap.ker_eq_bot], Submodule.mkQ_surjective _⟩
    simp only [Ideal.ofList_nil, Submodule.bot_smul]
    exact LinearMap.ker_eq_bot_of_injective (map_bijective _ hbij).1
  | cons r rs ih =>
    obtain ⟨h0, h1⟩ := bounded_torsion_cons htors
    obtain ⟨k₀, hk₀⟩ := h0
    set I := Ideal.span {a}
    set e := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs
    -- the completed projection onto `M ⧸ r M`, as an `R`-linear map
    set f := (map I (r • ⊤ : Submodule R M).mkQ).restrictScalars R
    -- `e` sends the class of `m` to the class of the class of `m`: it is built from
    -- `Submodule.quotEquivOfEq` and `Submodule.quotientQuotientEquivQuotientSup`, which act on
    -- representatives in exactly this way (Mathlib proves its naturality the same way)
    have hcomp : e.toLinearMap ∘ₗ (Ideal.ofList (r :: rs) • ⊤ : Submodule R M).mkQ =
        (Ideal.ofList rs • ⊤ : Submodule R (QuotSMulTop r M)).mkQ ∘ₗ
          (r • ⊤ : Submodule R M).mkQ :=
      LinearMap.ext fun _ ↦ rfl
    have hf : LinearMap.range f = ⊤ :=
      LinearMap.range_eq_top.mpr (map_surjective _ (Submodule.mkQ_surjective _))
    have hmap : (Ideal.ofList rs • ⊤ : Submodule R (AdicCompletion I (QuotSMulTop r M))) =
        (Ideal.ofList rs • ⊤ : Submodule R (AdicCompletion I M)).map f := by
      rw [Submodule.map_smul'', Submodule.map_top, hf]
    have he : Function.Injective (map I e.toLinearMap) := (map_bijective _ e.bijective).1
    -- transporting along `e`, the kernel of the projection out of `M̂` is the preimage under `f`
    -- of the kernel of the completed projection out of `(M ⧸ r M)^`
    have hker : LinearMap.ker ((map I
          (Ideal.ofList (r :: rs) • ⊤ : Submodule R M).mkQ).restrictScalars R) =
        (LinearMap.ker ((map I (Ideal.ofList rs • ⊤ :
          Submodule R (QuotSMulTop r M)).mkQ).restrictScalars R)).comap f := by
      ext y
      rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker,
        LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
        LinearMap.restrictScalars_apply, ← (map I e.toLinearMap).map_eq_zero_iff he,
        ← LinearMap.comp_apply, map_comp, hcomp, ← map_comp, LinearMap.comp_apply]
    -- by induction that kernel is `(r₂, …, rₙ)` times `(M ⧸ r M)^`, the image under `f` of
    -- `(r₂, …, rₙ) M̂`, whose preimage is `(r₂, …, rₙ) M̂ ⊔ ker f = (r₂, …, rₙ) M̂ ⊔ r M̂`
    rw [hker, ih h1, hmap, Submodule.comap_map_eq, ker_map_mkQ_smul_top_of_bounded_torsion hk₀,
      Ideal.ofList_cons_smul, sup_comm]

/-- If each quotient `M ⧸ (r₁, …, rᵢ) M`, `1 ≤ i ≤ n`, has bounded `a`-power torsion, then
`(a)`-adic completion commutes with the quotient by `rs = [r₁, …, rₙ]`:
`M̂ ⧸ (r₁, …, rₙ) M̂ ≃ (M ⧸ (r₁, …, rₙ) M)^`. -/
noncomputable def quotOfListSMulTopEquiv {rs : List R}
    (htors : ∀ i < rs.length, ∃ k, ∀ (n : ℕ)
      (y : M ⧸ (Ideal.ofList (rs.take (i + 1)) • ⊤ : Submodule R M)),
        a ^ n • y = 0 → a ^ k • y = 0) :
    (AdicCompletion (Ideal.span {a}) M ⧸
        (Ideal.ofList rs • ⊤ : Submodule R (AdicCompletion (Ideal.span {a}) M))) ≃ₗ[R]
      AdicCompletion (Ideal.span {a}) (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) :=
  (Submodule.quotEquivOfEq _ _ (ker_map_mkQ_ofList_smul_top_of_bounded_torsion htors).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (map_surjective _ (Submodule.mkQ_surjective _)))

/-- The equivalence `M̂ ⧸ (r₁, …, rₙ) M̂ ≃ (M ⧸ (r₁, …, rₙ) M)^` is induced by the completed
projection. -/
@[simp]
theorem quotOfListSMulTopEquiv_mk {rs : List R}
    (htors : ∀ i < rs.length, ∃ k, ∀ (n : ℕ)
      (y : M ⧸ (Ideal.ofList (rs.take (i + 1)) • ⊤ : Submodule R M)),
        a ^ n • y = 0 → a ^ k • y = 0)
    (y : AdicCompletion (Ideal.span {a}) M) :
    quotOfListSMulTopEquiv htors (Submodule.Quotient.mk y) =
      map (Ideal.span {a}) (Ideal.ofList rs • ⊤ : Submodule R M).mkQ y :=
  (rfl)

end AdicCompletion

namespace RingTheory.Sequence.IsWeaklyRegular

/-- **Weakly regular sequences survive principal-adic completion under bounded torsion.** If
`rs = [r₁, …, rₙ]` is weakly regular on `M` and each quotient `M ⧸ (r₁, …, rᵢ) M`, `1 ≤ i ≤ n`,
has bounded `a`-power torsion, then `rs` is weakly regular on the `(a)`-adic completion of `M`. -/
theorem adicCompletion_of_bounded_torsion {rs : List R} (hrs : IsWeaklyRegular M rs)
    (htors : ∀ i < rs.length, ∃ k, ∀ (n : ℕ)
      (y : M ⧸ (Ideal.ofList (rs.take (i + 1)) • ⊤ : Submodule R M)),
        a ^ n • y = 0 → a ^ k • y = 0) :
    IsWeaklyRegular (AdicCompletion (Ideal.span {a}) M) rs := by
  induction rs generalizing M with
  | nil => exact .nil R _
  | cons r rs ih =>
    rw [isWeaklyRegular_cons_iff] at hrs
    obtain ⟨⟨k₀, hk₀⟩, h1⟩ := bounded_torsion_cons htors
    exact .cons (hrs.1.adicCompletion_of_bounded_torsion hk₀)
      (((quotSMulTopEquiv hk₀).isWeaklyRegular_congr rs).mpr (ih hrs.2 h1))

/-- A weakly regular sequence `rs = [r₁, …, rₙ]` of a ring `A` such that each quotient
`A ⧸ (r₁, …, rᵢ)`, `1 ≤ i ≤ n`, has bounded `a`-power torsion stays weakly regular in the
`(a)`-adic completion of `A`. -/
theorem map_algebraMap_adicCompletion_of_bounded_torsion {A : Type*} [CommRing A] {a : A}
    {rs : List A} (hrs : IsWeaklyRegular A rs)
    (htors : ∀ i < rs.length, ∃ k, ∀ (n : ℕ) (y : A ⧸ Ideal.ofList (rs.take (i + 1))),
        a ^ n • y = 0 → a ^ k • y = 0) :
    IsWeaklyRegular (AdicCompletion (Ideal.span {a}) A)
      (rs.map (algebraMap A (AdicCompletion (Ideal.span {a}) A))) :=
  -- `I • ⊤ = I` for an ideal `I` viewed as a submodule of `A`
  (isWeaklyRegular_map_algebraMap_iff _ _ rs).mpr (hrs.adicCompletion_of_bounded_torsion
    fun i hi ↦ by rw [Ideal.smul_eq_mul, Ideal.mul_top]; exact htors i hi)

end RingTheory.Sequence.IsWeaklyRegular

namespace AdicCompletion

variable {A : Type*} [CommRing A] {a : A} {rs : List A}

/-- If each quotient `A ⧸ (r₁, …, rᵢ)`, `1 ≤ i ≤ n`, has bounded `a`-power torsion, then the kernel
of the map of `(a)`-adic completions induced by `A → A ⧸ (r₁, …, rₙ)` is the extension of
`(r₁, …, rₙ)` to the completed ring. -/
theorem ker_mapₐ_ofId_quotient_ofList_of_bounded_torsion
    (htors : ∀ i < rs.length, ∃ k, ∀ (n : ℕ) (y : A ⧸ Ideal.ofList (rs.take (i + 1))),
        a ^ n • y = 0 → a ^ k • y = 0) :
    RingHom.ker (mapₐ (I := Ideal.span {a})
        (I' := (Ideal.span {a}).map (algebraMap A (A ⧸ Ideal.ofList rs)))
        (Algebra.ofId A (A ⧸ Ideal.ofList rs))
        (fun _ hx ↦ Ideal.mem_comap.mpr (Ideal.mem_map_of_mem _ hx)) :
        AdicCompletion (Ideal.span {a}) A →+* AdicCompletion
          ((Ideal.span {a}).map (algebraMap A (A ⧸ Ideal.ofList rs))) (A ⧸ Ideal.ofList rs)) =
      (Ideal.ofList rs).map (algebraMap A (AdicCompletion (Ideal.span {a}) A)) := by
  have hJ : (Ideal.ofList rs • ⊤ : Submodule A A) = Ideal.ofList rs := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hker := ker_map_mkQ_ofList_smul_top_of_bounded_torsion (M := A) (a := a) (rs := rs)
    fun i hi ↦ by rw [Ideal.smul_eq_mul, Ideal.mul_top]; exact htors i hi
  rw [hJ, Ideal.smul_top_eq_map] at hker
  refine Ideal.ext fun x ↦ ?_
  rw [RingHom.mem_ker, ← Submodule.restrictScalars_mem A, ← hker, LinearMap.mem_ker,
    LinearMap.restrictScalars_apply, RingHom.coe_coe,
    ← mapAlgebraMapLinearEquiv_map_algebraLinearMap,
    map_eq_zero_iff _ (mapAlgebraMapLinearEquiv _ _ _).injective]
  -- `Algebra.linearMap A (A ⧸ J)` and `J.mkQ` both send `x` to its class in `A ⧸ J`
  rfl

/-- If each quotient `A ⧸ (r₁, …, rᵢ)`, `1 ≤ i ≤ n`, has bounded `a`-power torsion, then
`(a)`-adic completion of the ring `A` commutes with the quotient by `rs = [r₁, …, rₙ]`:
`Â ⧸ (r₁, …, rₙ) Â ≃ (A ⧸ (r₁, …, rₙ))^` as `A`-algebras. -/
noncomputable def quotientOfListEquiv
    (htors : ∀ i < rs.length, ∃ k, ∀ (n : ℕ) (y : A ⧸ Ideal.ofList (rs.take (i + 1))),
        a ^ n • y = 0 → a ^ k • y = 0) :
    (AdicCompletion (Ideal.span {a}) A ⧸
        (Ideal.ofList rs).map (algebraMap A (AdicCompletion (Ideal.span {a}) A))) ≃ₐ[A]
      AdicCompletion ((Ideal.span {a}).map (Ideal.Quotient.mk (Ideal.ofList rs)))
        (A ⧸ Ideal.ofList rs) :=
  (Ideal.quotientEquivAlgOfEq A
    (ker_mapₐ_ofId_quotient_ofList_of_bounded_torsion htors).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (mapₐ_ofId_quotient_surjective _ _))

/-- The equivalence `Â ⧸ (r₁, …, rₙ) Â ≃ (A ⧸ (r₁, …, rₙ))^` is induced by the map of
completions of the quotient map `A → A ⧸ (r₁, …, rₙ)`. -/
@[simp]
theorem quotientOfListEquiv_mk
    (htors : ∀ i < rs.length, ∃ k, ∀ (n : ℕ) (y : A ⧸ Ideal.ofList (rs.take (i + 1))),
        a ^ n • y = 0 → a ^ k • y = 0)
    (x : AdicCompletion (Ideal.span {a}) A) :
    quotientOfListEquiv htors (Ideal.Quotient.mk _ x) =
      mapₐ (I := Ideal.span {a})
        (I' := (Ideal.span {a}).map (algebraMap A (A ⧸ Ideal.ofList rs)))
        (Algebra.ofId A (A ⧸ Ideal.ofList rs))
        (fun _ hx ↦ Ideal.mem_comap.mpr (Ideal.mem_map_of_mem _ hx)) x := by
  simp [quotientOfListEquiv]

end AdicCompletion
