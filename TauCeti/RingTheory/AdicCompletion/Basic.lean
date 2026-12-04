/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Adic limits and the map to the adic completion

Let `I` be an ideal of a commutative ring `R` and `M` an `I`-adically Hausdorff `R`-module. An
`I`-adic limit of a sequence in `M` is unique, and `R`-linear maps preserve `I`-adic convergence,
since they map `I ^ n • M` into `I ^ n • M`. Consequently a linear map fixing every term of a
sequence fixes its `I`-adic limit. This is how a fixed-point equation such as `c * x = x` passes
from the terms of an `I`-adically convergent sequence in an algebra to its limit.

The coordinates of an element of the completion `AdicCompletion I M` are compatible: a
representative of its coordinate modulo `I ^ n` also represents its coordinate modulo `I ^ m` for
every `m ≤ n`. The canonical map `M → AdicCompletion I M` reflects the `I`-adic filtration:
`x ∈ I ^ n • M` exactly when its image lies in `I ^ n` times the completion.

The kernel of the canonical map `AdicCompletion.of I M : M → M̂` is `⋂ₙ Iⁿ M`, so it vanishes
exactly when `M` is `I`-adically Hausdorff. When `I` is finitely generated, `I M̂` is the kernel of
the evaluation at level one; hence the image of `M` and `I M̂` together span `M̂`, and an element of
`M` whose image lies in `I M̂` already lies in `I M`. These are the facts that the regular-element
reduction results in `TauCeti.RingTheory.AdicCompletion.Regular.Reduction` consume.

## Main results

* `IsPrecomplete.exists_eventually_sub_mem`, `IsHausdorff.eq_of_eventually_sub_mem`: a sequence
  that is eventually constant modulo each `I ^ n • M` has an `I`-adic limit in a precomplete
  module, and this limit is unique in a Hausdorff module.
* `IsHausdorff.map_eq_of_forall_sub_mem`: an `R`-linear endomorphism of an `I`-adically Hausdorff
  module that fixes every term of a sequence fixes its `I`-adic limit.
* `AdicCompletion.transitionMap_mk`: the transition maps send the class of an element to its
  class.
* `AdicCompletion.val_eq_mk_of_le`: a representative of a coordinate of an element of the
  completion represents all its lower coordinates.
* `IsHausdorff.iInf_pow_smul_top_eq_bot_of_span_singleton`: in an `(r)`-adically Hausdorff
  module, `⋂ₙ rⁿ M = 0`.
* `AdicCompletion.ker_of`, `AdicCompletion.ker_of_span_singleton`: the kernel of `M → M̂` is
  `⋂ₙ Iⁿ M`.
* `AdicCompletion.range_of_sup_smul_top_eq_top`: for finitely generated `I`, the image of `M` and
  `I M̂` span `M̂`.
* `AdicCompletion.comap_of_smul_top_le`: for finitely generated `I`, an element of `M` whose image
  lies in `I M̂` lies in `I M`.
* `AdicCompletion.of_mem_pow_smul_top_iff`: `of I M x ∈ I ^ n • ⊤` if and only if
  `x ∈ I ^ n • ⊤`.
-/

public section

variable {R : Type*} [CommRing R] (I : Ideal R) {M : Type*} [AddCommGroup M] [Module R M]

variable {I} in
/-- In an `I`-adically precomplete module, a sequence which is eventually constant modulo each
`I ^ n • M` has an `I`-adic limit. -/
theorem IsPrecomplete.exists_eventually_sub_mem [IsPrecomplete I M] {u : ℕ → M}
    (hu : ∀ n, ∃ b, ∀ k, b ≤ k → u k - u b ∈ I ^ n • (⊤ : Submodule R M)) :
    ∃ L : M, ∀ n, ∀ᶠ k in Filter.atTop, u k - L ∈ I ^ n • (⊤ : Submodule R M) := by
  choose b hb using hu
  -- a monotone choice of thresholds `B n ≥ b m` for all `m ≤ n`
  let B (n : ℕ) : ℕ := (Finset.range (n + 1)).sup b
  have hbB {m n : ℕ} (h : m ≤ n) : b m ≤ B n :=
    Finset.le_sup (f := b) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  have hB : Monotone B := fun m n h ↦ Finset.sup_mono (Finset.range_mono (by omega))
  obtain ⟨L, hL⟩ := IsPrecomplete.prec ‹_› (f := fun n ↦ u (B n)) fun {m n} hmn ↦ by
    have := sub_mem (hb m (B m) (hbB le_rfl)) (hb m (B n) ((hbB le_rfl).trans (hB hmn)))
    rwa [sub_sub_sub_cancel_right, ← SModEq.sub_mem] at this
  refine ⟨L, fun n ↦ Filter.eventually_atTop.2 ⟨B n, fun k hk ↦ ?_⟩⟩
  have := add_mem (sub_mem (hb n k ((hbB le_rfl).trans hk)) (hb n (B n) (hbB le_rfl)))
    (SModEq.sub_mem.1 (hL n))
  rwa [sub_sub_sub_cancel_right, sub_add_sub_cancel] at this

variable {I} in
/-- In an `I`-adically Hausdorff module, a sequence has at most one `I`-adic limit. -/
theorem IsHausdorff.eq_of_eventually_sub_mem [IsHausdorff I M] {u : ℕ → M} {L L' : M}
    (hL : ∀ n, ∀ᶠ k in Filter.atTop, u k - L ∈ I ^ n • (⊤ : Submodule R M))
    (hL' : ∀ n, ∀ᶠ k in Filter.atTop, u k - L' ∈ I ^ n • (⊤ : Submodule R M)) : L = L' := by
  refine (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n ↦ SModEq.sub_mem.2 ?_
  obtain ⟨k, hk, hk'⟩ := ((hL n).and (hL' n)).exists
  have := sub_mem hk' hk
  rwa [sub_sub_sub_cancel_left] at this

/-- In an `I`-adically Hausdorff module, an `R`-linear endomorphism that fixes every term of a
sequence fixes its `I`-adic limit. -/
theorem IsHausdorff.map_eq_of_forall_sub_mem [IsHausdorff I M] (g : M →ₗ[R] M) {L : M}
    {x : ℕ → M} (hx : ∀ n, g (x n) = x n) (hL : ∀ n, L - x n ∈ I ^ n • (⊤ : Submodule R M)) :
    g L = L := by
  refine sub_eq_zero.mp <| IsHausdorff.haus' (I := I) (g L - L) fun n ↦ SModEq.sub_mem.mpr ?_
  have hsplit : g L - L - 0 = g (L - x n) - (L - x n) := by
    rw [map_sub, hx n, sub_zero, sub_sub_sub_cancel_right]
  rw [hsplit]
  exact sub_mem (Submodule.smul_top_le_comap_smul_top _ g (hL n)) (hL n)

/-- The transition map `M ⧸ I ^ n • M → M ⧸ I ^ m • M` sends the class of `a` to the class
of `a`. -/
@[simp]
theorem AdicCompletion.transitionMap_mk {m n : ℕ} (hmn : m ≤ n) (a : M) :
    transitionMap I M hmn (Submodule.Quotient.mk a) = Submodule.Quotient.mk a :=
  rfl

/-- A representative of the coordinate modulo `I ^ n` of an element of the `I`-adic completion
also represents its coordinate modulo `I ^ m` for every `m ≤ n`. -/
theorem AdicCompletion.val_eq_mk_of_le {x : AdicCompletion I M} {m n : ℕ} (hmn : m ≤ n) {a : M}
    (ha : x.val n = Submodule.Quotient.mk a) : x.val m = Submodule.Quotient.mk a := by
  rw [← x.property hmn, ha, AdicCompletion.transitionMap_mk]

variable {I} in
/-- The canonical map `M → AdicCompletion I M` reflects the `I`-adic filtration: `of I M x` lies in
`I ^ n` times the completion exactly when `x ∈ I ^ n • M`. The `n`-th coordinate of `of I M x` is
the class of `x` modulo `I ^ n • M`, and it vanishes on `I ^ n` times the completion. -/
theorem AdicCompletion.of_mem_pow_smul_top_iff {n : ℕ} {x : M} :
    of I M x ∈ (I ^ n • ⊤ : Submodule R (AdicCompletion I M)) ↔
      x ∈ (I ^ n • ⊤ : Submodule R M) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ Submodule.smul_top_le_comap_smul_top _ (of I M) hx⟩
  have := pow_smul_top_le_ker_eval I n hx
  rwa [LinearMap.mem_ker, eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

open Pointwise

/-- In an `(r)`-adically Hausdorff module, `⋂ₙ rⁿ M = 0`. -/
theorem IsHausdorff.iInf_pow_smul_top_eq_bot_of_span_singleton {r : R}
    (h : IsHausdorff (Ideal.span {r}) M) : ⨅ n : ℕ, (r ^ n • ⊤ : Submodule R M) = ⊥ := by
  simpa only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] using h.iInf_pow_smul

namespace AdicCompletion

open Submodule

/-- The kernel of the map from a module to its `I`-adic completion is `⋂ₙ Iⁿ M`. -/
@[simp]
theorem ker_of (M : Type*) [AddCommGroup M] [Module R M] :
    LinearMap.ker (of I M) = ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M) := by
  ext x
  simp only [LinearMap.mem_ker, mem_iInf]
  refine ⟨fun hx n ↦ ?_, fun hx ↦ AdicCompletion.ext fun n ↦ ?_⟩
  · have := congrArg (fun y ↦ y.val n) hx
    simpa [of_apply, Submodule.Quotient.mk_eq_zero] using this
  · simpa [of_apply, Submodule.Quotient.mk_eq_zero] using hx n

/-- For a finitely generated ideal `I`, the image of `M` and `I M̂` span the `I`-adic
completion `M̂`. -/
theorem range_of_sup_smul_top_eq_top {I : Ideal R} (hI : I.FG) (M : Type*) [AddCommGroup M]
    [Module R M] : LinearMap.range (of I M) ⊔ I • ⊤ = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (eval I M 1 y)
  have hy : y - of I M m ∈ I ^ 1 • (⊤ : Submodule R (AdicCompletion I M)) := by
    rw [pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, eval_of, ← hm, mkQ_apply,
      sub_self]
  simpa using add_mem_sup (LinearMap.mem_range_self (of I M) m) hy

/-- For a finitely generated ideal `I`, an element of `M` whose image in the `I`-adic completion
lies in `I M̂` already lies in `I M`. -/
theorem comap_of_smul_top_le {I : Ideal R} (hI : I.FG) (M : Type*) [AddCommGroup M]
    [Module R M] : (I • ⊤ : Submodule R (AdicCompletion I M)).comap (of I M) ≤ I • ⊤ := by
  intro m hm
  have hm' : of I M m ∈ I ^ 1 • (⊤ : Submodule R (AdicCompletion I M)) := by rwa [pow_one]
  rwa [pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, eval_of, mkQ_apply,
    Submodule.Quotient.mk_eq_zero, pow_one] at hm'

/-- The kernel of the map from a module to its `(r)`-adic completion is `⋂ₙ rⁿ M`. -/
theorem ker_of_span_singleton (r : R) (M : Type*) [AddCommGroup M] [Module R M] :
    LinearMap.ker (of (Ideal.span {r}) M) = ⨅ n : ℕ, r ^ n • (⊤ : Submodule R M) := by
  simp [Ideal.span_singleton_pow, ideal_span_singleton_smul]

end AdicCompletion

namespace TauCeti

section Filtration

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- Membership in the `a`-adic filtration of an algebra, tested by divisibility: `y` lies in
`(span {a}) ^ n • ⊤` as an `A`-submodule of `B` if and only if `(algebraMap A B a) ^ n`
divides `y`. -/
theorem mem_span_singleton_pow_smul_top_algebraMap_iff (a : A) (n : ℕ) (y : B) :
    y ∈ ((Ideal.span {a}) ^ n • ⊤ : Submodule A B) ↔ (algebraMap A B a) ^ n ∣ y := by
  constructor
  · intro hy
    induction hy using Submodule.smul_induction_on' with
    | smul c hc z _ =>
      simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc
      obtain ⟨d, rfl⟩ := hc
      exact ⟨algebraMap A B d * z, by
        rw [Algebra.smul_def, map_mul, map_pow, mul_assoc]⟩
    | add _ _ _ _ ih₁ ih₂ => exact dvd_add ih₁ ih₂
  · rintro ⟨z, rfl⟩
    rw [← map_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul
      (by simp [Ideal.span_singleton_pow]) Submodule.mem_top

/-- Membership in the principal filtration of a ring, tested by divisibility: `y` lies in
`(span {q}) ^ n • ⊤` if and only if `q ^ n` divides `y`. -/
theorem mem_span_singleton_pow_smul_top_iff {E : Type*} [CommRing E] (q : E) (n : ℕ)
    (y : E) :
    y ∈ ((Ideal.span {q}) ^ n • ⊤ : Submodule E E) ↔ q ^ n ∣ y := by
  have h := mem_span_singleton_pow_smul_top_algebraMap_iff (A := E) (B := E) q n y
  simpa using h

/-- **Transfer of adic completeness along an equality of filtrations.** If the
`I`-adic filtration of a module `M` over a commutative ring `R` agrees, as sets,
with the `K`-adic filtration for a second commutative ring `R'` acting on `M`,
then `K`-adic completeness of `M` implies `I`-adic completeness. -/
theorem isAdicComplete_of_filtration_eq {R : Type*} [CommRing R] {R' : Type*}
    [CommRing R'] {M : Type*} [AddCommGroup M] [Module R M] [Module R' M]
    {I : Ideal R} {K : Ideal R'}
    (h : ∀ (n : ℕ) (y : M), y ∈ (I ^ n • ⊤ : Submodule R M) ↔
      y ∈ (K ^ n • ⊤ : Submodule R' M))
    [IsAdicComplete K M] :
    IsAdicComplete I M := by
  have hH : IsHausdorff I M := ⟨fun x hx ↦ by
    apply (inferInstance : IsHausdorff K M).haus x
    intro n
    have hxn : x ∈ (I ^ n • ⊤ : Submodule R M) := by
      have hxn := hx n
      rwa [SModEq.sub_mem, sub_zero] at hxn
    rw [SModEq.sub_mem, sub_zero]
    exact (h n x).mp hxn⟩
  have hP : IsPrecomplete I M := ⟨fun f hf ↦ by
    obtain ⟨L, hL⟩ := (inferInstance : IsPrecomplete K M).prec' f
      fun {m n} hmn ↦ by
        have hfm : f m - f n ∈ (I ^ m • ⊤ : Submodule R M) :=
          SModEq.sub_mem.mp (hf hmn)
        exact SModEq.sub_mem.mpr ((h m _).mp hfm)
    exact ⟨L, fun n ↦ SModEq.sub_mem.mpr ((h n _).mpr (SModEq.sub_mem.mp (hL n)))⟩⟩
  exact { toIsHausdorff := hH, toIsPrecomplete := hP }

end Filtration


/-- Auxiliary: if a representative `a` of `w.val (n + 1)` lies in the `n`-th
filtration piece of `R`, then `w` lies in the `n`-th filtration piece of the
`a₀`-adic completion of `R`. -/
private theorem mem_of_quotient_mk_mem {R : Type*} [CommRing R] {a₀ : R}
    {w : AdicCompletion (Ideal.span {a₀}) R} {a : R} (n : ℕ)
    (ha : Submodule.Quotient.mk a = w.val (n + 1))
    (hmem : a ∈ ((Ideal.span {a₀}) ^ n • ⊤ : Submodule R R)) :
    w ∈ ((Ideal.span {a₀}) ^ n • ⊤ :
      Submodule R (AdicCompletion (Ideal.span {a₀}) R)) := by
  have hI : (Ideal.span {a₀}).FG := Submodule.fg_span_singleton _
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (R := R) (M := R) (n := n) hI]
  -- Membership in the kernel is the vanishing of the `n`-th coordinate. Write the
  -- zero as `Submodule.Quotient.mk 0`, the form in which
  -- `Submodule.Quotient.mk_eq_zero` applies: the quotient's own `0` is
  -- definitionally this class, but the rewrite below needs it in this form.
  change AdicCompletion.eval (Ideal.span {a₀}) R n w = Submodule.Quotient.mk 0
  have hle : w.val n = Submodule.Quotient.mk a :=
    AdicCompletion.val_eq_mk_of_le (Ideal.span {a₀}) (Nat.le_succ n) ha.symm
  rw [AdicCompletion.eval_apply, hle]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hmem

/-- An element of the `a₀`-adic completion killed by the image of a regular
element `a₀` lies in every filtration piece: a representative at level `n + 1`
of such an element is divisible by `a₀ ^ n`, by regularity of `a₀`. -/
private theorem mem_pow_smul_top_of_mul_eq_zero {R : Type*} [CommRing R] {a₀ : R}
    (ha₀ : IsSMulRegular R a₀) {w : AdicCompletion (Ideal.span {a₀}) R}
    (hw : AdicCompletion.of (Ideal.span {a₀}) R a₀ * w = 0) (n : ℕ) :
    w ∈ ((Ideal.span {a₀}) ^ n • ⊤ :
      Submodule R (AdicCompletion (Ideal.span {a₀}) R)) := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (w.val (n + 1))
  have hpa : a₀ * a ∈ ((Ideal.span {a₀}) ^ (n + 1) • ⊤ : Submodule R R) := by
    have h0 := (LinearMap.mem_ker).mp (show
      a₀ • w ∈ (AdicCompletion.eval (Ideal.span {a₀}) R (n + 1)).ker from by
      rw [LinearMap.mem_ker]
      have hsmul : a₀ • w = AdicCompletion.of (Ideal.span {a₀}) R a₀ * w := by
        rw [Algebra.smul_def, AdicCompletion.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
      rw [hsmul, hw, map_zero])
    rw [map_smul, AdicCompletion.eval_apply, ← ha, ← Submodule.Quotient.mk_smul,
      smul_eq_mul] at h0
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have hdvd : a₀ ^ (n + 1) ∣ a₀ * a :=
    (mem_span_singleton_pow_smul_top_iff a₀ (n + 1) (a₀ * a)).mp hpa
  obtain ⟨c, hc⟩ := hdvd
  have ha_eq : a = a₀ ^ n * c :=
    ha₀ (show a₀ • a = a₀ • (a₀ ^ n * c) by
      -- The scalar action of `R` on itself is its multiplication.
      change a₀ * a = a₀ * (a₀ ^ n * c)
      exact hc.trans ((congrArg (· * c) (pow_succ' a₀ n)).trans (mul_assoc _ _ _)))
  have hmem : a ∈ ((Ideal.span {a₀}) ^ n • ⊤ : Submodule R R) :=
    (mem_span_singleton_pow_smul_top_iff a₀ n a).mpr ⟨c, ha_eq⟩
  exact mem_of_quotient_mk_mem n ha hmem

end TauCeti

namespace AdicCompletion

/-- Regularity survives principal adic completion: if `a` is a regular element
of a commutative ring `R`, then its image in the `a`-adic completion of `R` is
regular. -/
theorem isSMulRegular_of_isSMulRegular {R : Type*} [CommRing R] {a : R}
    (ha : IsSMulRegular R a) :
    IsSMulRegular (AdicCompletion (Ideal.span {a}) R)
      (AdicCompletion.of (Ideal.span {a}) R a) := by
  rw [← isLeftRegular_iff]
  intro u v huv
  have huv' : AdicCompletion.of (Ideal.span {a}) R a * u =
      AdicCompletion.of (Ideal.span {a}) R a * v := huv
  have hw : AdicCompletion.of (Ideal.span {a}) R a * (u - v) = 0 := by
    have h3 : AdicCompletion.of (Ideal.span {a}) R a * (u - v) =
        AdicCompletion.of (Ideal.span {a}) R a * u -
          AdicCompletion.of (Ideal.span {a}) R a * v :=
      mul_sub _ _ _
    rw [h3, huv', sub_self]
  have h0 : u - v = 0 := by
    apply AdicCompletion.ext
    intro n
    have hn := TauCeti.mem_pow_smul_top_of_mul_eq_zero ha hw n
    have hI : (Ideal.span {a}).FG := Submodule.fg_span_singleton _
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (R := R) (M := R) (n := n)
        hI] at hn
    have hn2 := (LinearMap.mem_ker (f := AdicCompletion.eval
      (Ideal.span {a}) R n)).mp hn
    rw [AdicCompletion.eval_apply] at hn2
    rw [hn2]
    exact (AdicCompletion.val_zero_apply
      (I := Ideal.span {a}) (M := R) (n := n)).symm
  exact sub_eq_zero.mp h0

end AdicCompletion
