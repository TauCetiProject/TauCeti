/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.RingTheory.LambdaRing.Gamma.Basic
public import TauCeti.RingTheory.LambdaRing.NonUnital.Basic
import TauCeti.RingTheory.LambdaRing.Gamma.Lambda

/-!
# The γ-filtration of a nonunital λ-algebra

Let `I` be a nonunital pre-λ algebra over a pre-λ ring `R`. Its γ-operations
`γⁿ⁺¹ x = ∑ j ≤ n, (n choose j) λʲ⁺¹ x` are again a nonunital pre-λ structure, and the γ-operations
of the unitization `R ⊕ I` are those of `R` and of `I`.

For an ideal `K` of `R ⊕ I`, usually the kernel of an augmentation, the γ-filtration `Fⁿ` of `K`
induces the filtration `Fⁿ I = I ∩ Fⁿ` of `I`. It is decreasing and multiplicative, also for the
action of the γ-filtration of `R`, and natural in `I`. The filtration depends on the augmentation of
`R ⊕ I`, not only on `I`: its first step consists of the elements of `I` in the kernel. If `I` is a
nonunital λ-algebra and `ψᵏ` is the identity modulo `F¹` for `k ≥ 1`, then `ψᵏ` acts on
`Fⁿ I / Fⁿ⁺¹ I` as multiplication by `kⁿ` and, for `n ≥ 1`, `λᵏ` as multiplication by
`(-1)ᵏ⁻¹ kⁿ⁻¹` and `γⁿ` as multiplication by `(-1)ⁿ⁻¹ (n - 1)!`.

If all products in `I` are zero and the augmentation vanishes on `I`, then `Fⁿ I` is spanned by the
elements `a • γʲ x` with `a ∈ Fⁱ R` and `i + j ≥ n`.

## Main definitions

* `TauCeti.NonUnitalPreLambdaStructure.gamma`: the γ-operations of a nonunital pre-λ ring.
* `TauCeti.NonUnitalPreLambdaHom.gamma`: a morphism, as a morphism of the γ-structures.
* `TauCeti.PreLambdaStructure.nonUnitalGammaFiltration`: the filtration `Fⁿ I = I ∩ Fⁿ`.

## Main results

* `TauCeti.PreLambdaStructure.gamma_unitization`: the γ-operations of the unitization.
* `TauCeti.PreLambdaStructure.mem_nonUnitalGammaFiltration_one`: `F¹ I = I ∩ K` for a λ-ideal `K`.
* `TauCeti.PreLambdaStructure.nonUnitalGammaFiltration_comap_fst_one`: `F¹ I = I` if the
  augmentation vanishes on `I`.
* `TauCeti.PreLambdaStructure.smul_mem_nonUnitalGammaFiltration`: `Fᵐ R • Fⁿ I ⊆ Fᵐ⁺ⁿ I`.
* `TauCeti.NonUnitalPreLambdaHom.map_mem_nonUnitalGammaFiltration`: naturality.
* `TauCeti.PreLambdaStructure.nonUnitalGammaFiltration_comap_fst_eq_span`: generators of the
  filtration for zero multiplication.

In the namespace `TauCeti.NonUnitalPreLambdaStructure.IsSpecialOver`, for a nonunital λ-algebra:

* `adams_sub_pow_smul_mem_nonUnitalGammaFiltration`: `ψᵏ x ≡ kⁿ x` modulo `Fⁿ⁺¹ I` for `x ∈ Fⁿ I`.
* `lambda_mem_nonUnitalGammaFiltration`: `λᵏ` preserves `Fⁿ I`.
* `lambda_sub_neg_one_pow_mul_pow_smul_mem_nonUnitalGammaFiltration`: `λᵏ x ≡ (-1)ᵏ⁺¹ kⁿ⁻¹ x`
  modulo `Fⁿ⁺¹ I` for `x ∈ Fⁿ I`.
* `gamma_lambda_sub_neg_one_pow_mul_factorial_mul_stirlingSecond_smul_mem_nonUnitalGammaFiltration`:
  `γᵏ x ≡ (-1)ᵏ⁺¹ (k - 1)! S(n, k) x` modulo `Fⁿ⁺¹ I` for `x ∈ Fⁿ I`.
* `gamma_lambda_self_sub_neg_one_pow_mul_factorial_smul_mem_nonUnitalGammaFiltration`:
  `γⁿ x ≡ (-1)ⁿ⁺¹ (n - 1)! x` modulo `Fⁿ⁺¹ I` for `x ∈ Fⁿ I`.

## References

* C. Soulé, *Opérations en K-théorie algébrique*, Canad. J. Math. 37 (1985), §1.5.
* C. A. Weibel, *The K-book*, §II.4, Proposition 4.9, and §IV.5.
-/

public noncomputable section

open Finset Unitization

namespace TauCeti

variable {R I J : Type*} [CommRing R] [NonUnitalCommRing I] [Module R I] [IsScalarTower R I I]
  [SMulCommClass R I I]

/-! ### The γ-operations -/

section GammaOperations

variable (Λ : PreLambdaStructure R) (N : NonUnitalPreLambdaStructure I)

private theorem PreLambdaStructure.unitization_gamma_lambda_succ_inr (n : ℕ) (x : I) :
    (Λ.unitization N).gamma.lambda (n + 1) (x : Unitization R I) =
      ((∑ j ∈ range (n + 1), n.choose j • N.lambda (j + 1) x : I) : Unitization R I) := by
  rw [PreLambdaStructure.gamma_lambda_succ, inr_sum]
  exact sum_congr rfl fun j _ => by
    rw [Λ.unitization_lambda_inr N j.succ_ne_zero, inr_smul, nsmul_eq_mul]

/-- The γ-operations of a nonunital pre-λ ring, as a nonunital pre-λ structure:
`γⁿ⁺¹ x = ∑ j ≤ n, (n choose j) λʲ⁺¹ x`. -/
def NonUnitalPreLambdaStructure.gamma : NonUnitalPreLambdaStructure I :=
  ((PreLambdaStructure.binomial ℤ).unitization N).gamma.nonUnitalComap
    (inrNonUnitalAlgHom ℤ I).toNonUnitalRingHom
    (by rw [NonUnitalAlgHom.coe_toNonUnitalRingHom]
        exact fun x y hxy => inr_injective (R := ℤ) (by simpa using hxy))
    (fun n x => ∑ j ∈ range n, (n - 1).choose j • N.lambda (j + 1) x) (by simp) <| by
      rintro (_ | n) hn x
      · exact absurd rfl hn
      · simp only [NonUnitalAlgHom.coe_toNonUnitalRingHom, inrNonUnitalAlgHom_toFun,
          Nat.add_sub_cancel, PreLambdaStructure.unitization_gamma_lambda_succ_inr]

/-- The formula for the γ-operations: `γⁿ⁺¹ x = ∑ j ≤ n, (n choose j) λʲ⁺¹ x`. -/
theorem NonUnitalPreLambdaStructure.gamma_lambda_succ (n : ℕ) (x : I) :
    N.gamma.lambda (n + 1) x = ∑ j ∈ range (n + 1), n.choose j • N.lambda (j + 1) x := by
  rw [gamma, PreLambdaStructure.nonUnitalComap_lambda, Nat.add_sub_cancel]

omit [IsScalarTower R I I] [SMulCommClass R I I] in
/-- Morphisms of nonunital pre-λ algebras commute with the γ-operations. -/
@[simp]
theorem NonUnitalPreLambdaHom.map_gamma_lambda [NonUnitalCommRing J] [Module R J]
    {N : NonUnitalPreLambdaStructure I} {N' : NonUnitalPreLambdaStructure J}
    (f : NonUnitalPreLambdaHom R N N') (n : ℕ) (x : I) :
    f (N.gamma.lambda n x) = N'.gamma.lambda n (f x) := by
  cases n with
  | zero => simp
  | succ n => simp [NonUnitalPreLambdaStructure.gamma_lambda_succ, map_sum]

/-- A morphism of nonunital pre-λ algebras, as a morphism of their γ-structures. -/
def NonUnitalPreLambdaHom.gamma [NonUnitalCommRing J] [Module R J]
    {N : NonUnitalPreLambdaStructure I} {N' : NonUnitalPreLambdaStructure J}
    (f : NonUnitalPreLambdaHom R N N') : NonUnitalPreLambdaHom R N.gamma N'.gamma where
  __ := f.toNonUnitalAlgHom
  map_lambda' := f.map_gamma_lambda

omit [IsScalarTower R I I] [SMulCommClass R I I] in
@[simp]
theorem NonUnitalPreLambdaHom.coe_gamma [NonUnitalCommRing J] [Module R J]
    {N : NonUnitalPreLambdaStructure I} {N' : NonUnitalPreLambdaStructure J}
    (f : NonUnitalPreLambdaHom R N N') : ⇑f.gamma = f :=
  (rfl)

/-- The γ-operations of the unitization are those of `R` and of `I`. -/
@[simp]
theorem PreLambdaStructure.gamma_unitization :
    (Λ.unitization N).gamma = Λ.gamma.unitization N.gamma := by
  refine eq_unitization _ _ (fun n a => ?_) ?_
  · simpa only [unitizationInl_apply] using
      (PreLambdaHom.map_gamma_lambda Λ (Λ.unitizationInl N) n a).symm
  · rintro (_ | n) hn x
    · exact absurd rfl hn
    · rw [Λ.unitization_gamma_lambda_succ_inr, N.gamma_lambda_succ]

end GammaOperations

namespace PreLambdaStructure

variable (Λ : PreLambdaStructure R) (N : NonUnitalPreLambdaStructure I)

/-! ### The induced filtration -/

/-- The **γ-filtration of a nonunital λ-algebra** `I` over `R`: the intersection `I ∩ Fⁿ` of `I`
with the γ-filtration of an ideal `K` of the unitization `R ⊕ I`. In the main example `K` is the
kernel of an augmentation of `R ⊕ I`. -/
def nonUnitalGammaFiltration (K : Ideal (Unitization R I)) (n : ℕ) : Submodule R I :=
  (((Λ.unitization N).gammaFiltration K n).restrictScalars R).comap (inrHom R R I)

variable {Λ N} {K : Ideal (Unitization R I)} {m n : ℕ} {x y : I}

@[simp]
theorem mem_nonUnitalGammaFiltration : x ∈ Λ.nonUnitalGammaFiltration N K n ↔
    (x : Unitization R I) ∈ (Λ.unitization N).gammaFiltration K n :=
  Iff.rfl

@[simp]
theorem nonUnitalGammaFiltration_zero : Λ.nonUnitalGammaFiltration N K 0 = ⊤ := by
  ext; simp

/-- For the kernel `K` of an augmentation, the first step of the filtration is the kernel of the
augmentation on `I`. -/
theorem mem_nonUnitalGammaFiltration_one (hK : (Λ.unitization N).IsLambdaIdeal K) :
    x ∈ Λ.nonUnitalGammaFiltration N K 1 ↔ (x : Unitization R I) ∈ K := by
  rw [mem_nonUnitalGammaFiltration, gammaFiltration_one hK]

/-- The filtration is decreasing. -/
theorem nonUnitalGammaFiltration_antitone : Antitone (Λ.nonUnitalGammaFiltration N K) :=
  fun _ _ h _ hx => mem_nonUnitalGammaFiltration.2 <|
    gammaFiltration_antitone h (mem_nonUnitalGammaFiltration.1 hx)

/-- `Fᵐ R • Fⁿ I ⊆ Fᵐ⁺ⁿ I`. -/
theorem smul_mem_nonUnitalGammaFiltration {K₀ : Ideal R} (hK : K₀.map (Λ.unitizationInl N) ≤ K)
    {a : R} (ha : a ∈ Λ.gammaFiltration K₀ m) (hx : x ∈ Λ.nonUnitalGammaFiltration N K n) :
    a • x ∈ Λ.nonUnitalGammaFiltration N K (m + n) := by
  have ha' : (inl a : Unitization R I) ∈ (Λ.unitization N).gammaFiltration K m := by
    simpa using map_gammaFiltration_le (Λ.unitizationInl N) hK m (Ideal.mem_map_of_mem _ ha)
  rw [mem_nonUnitalGammaFiltration, ← inl_mul_inr]
  exact SetLike.mul_mem_graded ha' (mem_nonUnitalGammaFiltration.1 hx)

/-- `Fᵐ I * Fⁿ I ⊆ Fᵐ⁺ⁿ I`. -/
theorem mul_mem_nonUnitalGammaFiltration (hx : x ∈ Λ.nonUnitalGammaFiltration N K m)
    (hy : y ∈ Λ.nonUnitalGammaFiltration N K n) :
    x * y ∈ Λ.nonUnitalGammaFiltration N K (m + n) := by
  rw [mem_nonUnitalGammaFiltration, inr_mul]
  exact SetLike.mul_mem_graded (mem_nonUnitalGammaFiltration.1 hx)
    (mem_nonUnitalGammaFiltration.1 hy)

/-- `γⁿ x ∈ Fⁿ I` for `x ∈ I ∩ K`. -/
theorem gamma_lambda_mem_nonUnitalGammaFiltration (hx : (x : Unitization R I) ∈ K) :
    N.gamma.lambda n x ∈ Λ.nonUnitalGammaFiltration N K n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [mem_nonUnitalGammaFiltration, ← Λ.gamma.unitization_lambda_inr _ hn, ← gamma_unitization]
    exact gamma_lambda_mem_gammaFiltration hx n

/-- If the augmentation of `R ⊕ I` vanishes on `I`, that is, `K` is the preimage of an ideal `K₀` of
`R`, then `F¹ I = I`. -/
@[simp]
theorem nonUnitalGammaFiltration_comap_fst_one (K₀ : Ideal R) :
    Λ.nonUnitalGammaFiltration N (K₀.comap (fstHom R I)) 1 = ⊤ :=
  eq_top_iff.2 fun x _ => by
    simpa only [N.gamma.lambda_one] using
      gamma_lambda_mem_nonUnitalGammaFiltration (Λ := Λ) (N := N) (n := 1) (x := x)
        (K := K₀.comap (fstHom R I)) (by simp)

/-- Morphisms of nonunital pre-λ algebras compatible with the ideals preserve the filtration. -/
theorem _root_.TauCeti.NonUnitalPreLambdaHom.map_mem_nonUnitalGammaFiltration [NonUnitalCommRing J]
    [Module R J] [IsScalarTower R J J] [SMulCommClass R J J] {N' : NonUnitalPreLambdaStructure J}
    {K' : Ideal (Unitization R J)} (f : NonUnitalPreLambdaHom R N N')
    (hf : K.map (f.unitizationMap Λ) ≤ K') (hx : x ∈ Λ.nonUnitalGammaFiltration N K n) :
    f x ∈ Λ.nonUnitalGammaFiltration N' K' n := by
  simpa using map_gammaFiltration_le (f.unitizationMap Λ) hf n (Ideal.mem_map_of_mem _ hx)

/-! ### Zero multiplication -/

/-- The span of the elements `a • γʲ x` with `a ∈ Fⁱ R` and `i + j ≥ n`. -/
private abbrev squareZeroSpan (Λ : PreLambdaStructure R) (N : NonUnitalPreLambdaStructure I)
    (K₀ : Ideal R) (n : ℕ) : Submodule R I :=
  Submodule.span R {y | ∃ i j, n ≤ i + j ∧
    ∃ a ∈ Λ.gammaFiltration K₀ i, ∃ x, a • N.gamma.lambda j x = y}

omit [IsScalarTower R I I] [SMulCommClass R I I] in
private theorem smul_mem_squareZeroSpan {K₀ : Ideal R} {a : R} (ha : a ∈ Λ.gammaFiltration K₀ m)
    (hx : x ∈ squareZeroSpan Λ N K₀ n) : a • x ∈ squareZeroSpan Λ N K₀ (m + n) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, hn, b, hb, x, rfl⟩ := hy
    rw [smul_smul]
    exact Submodule.subset_span
      ⟨m + i, j, by omega, a * b, SetLike.mul_mem_graded ha hb, x, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | smul b y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ b hy

omit [IsScalarTower R I I] [SMulCommClass R I I] in
private theorem smul_mem_squareZeroSpan_of_mem {K₀ : Ideal R} {a : R}
    (ha : a ∈ Λ.gammaFiltration K₀ n) (x : I) : a • x ∈ squareZeroSpan Λ N K₀ n :=
  Submodule.subset_span ⟨n, 1, n.le_succ, a, ha, x, by simp⟩

/-- For zero multiplication on `I`, the ideal `Fⁿ R ⊕ squareZeroSpan n` of the unitization. -/
private def squareZeroIdeal (Λ : PreLambdaStructure R) (N : NonUnitalPreLambdaStructure I)
    (h : ∀ x y : I, x * y = 0) (K₀ : Ideal R) (n : ℕ) : Ideal (Unitization R I) where
  carrier := {z | z.fst ∈ Λ.gammaFiltration K₀ n ∧ z.snd ∈ squareZeroSpan Λ N K₀ n}
  add_mem' hy hz := ⟨add_mem hy.1 hz.1, add_mem hy.2 hz.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' c z hz := by
    refine ⟨Ideal.mul_mem_left _ _ hz.1, ?_⟩
    rw [smul_eq_mul, snd_mul, h, add_zero]
    exact add_mem (Submodule.smul_mem _ _ hz.2) (smul_mem_squareZeroSpan_of_mem hz.1 _)

private theorem mem_squareZeroIdeal {h : ∀ x y : I, x * y = 0} {K₀ : Ideal R}
    {z : Unitization R I} : z ∈ squareZeroIdeal Λ N h K₀ n ↔
      z.fst ∈ Λ.gammaFiltration K₀ n ∧ z.snd ∈ squareZeroSpan Λ N K₀ n :=
  Iff.rfl

private theorem squareZeroIdeal_gradedMonoid (h : ∀ x y : I, x * y = 0) (K₀ : Ideal R) :
    SetLike.GradedMonoid (squareZeroIdeal Λ N h K₀) where
  one_mem := mem_squareZeroIdeal.2 ⟨by simp, by simp⟩
  mul_mem i j y z hy hz := by
    rw [mem_squareZeroIdeal] at hy hz ⊢
    refine ⟨SetLike.mul_mem_graded hy.1 hz.1, ?_⟩
    rw [snd_mul, h, add_zero]
    exact add_mem (smul_mem_squareZeroSpan hy.1 hz.2)
      (add_comm i j ▸ smul_mem_squareZeroSpan hz.1 hy.2)

/-- **The filtration for zero multiplication.** If the product of `I` is zero and the augmentation
of `R ⊕ I` vanishes on `I`, that is, `K` is the preimage of an ideal `K₀` of `R`, then `Fⁿ I` is
spanned by the elements `a • γʲ x` with `a ∈ Fⁱ R` and `i + j ≥ n`. For `i = 0` these are the
multiples of `γʲ x` with `j ≥ n`, and those with `j = 0` vanish. -/
theorem nonUnitalGammaFiltration_comap_fst_eq_span (h : ∀ x y : I, x * y = 0) (K₀ : Ideal R)
    (n : ℕ) : Λ.nonUnitalGammaFiltration N (K₀.comap (fstHom R I)) n =
      Submodule.span R {y | ∃ i j, n ≤ i + j ∧
        ∃ a ∈ Λ.gammaFiltration K₀ i, ∃ x, a • N.gamma.lambda j x = y} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have := squareZeroIdeal_gradedMonoid (Λ := Λ) (N := N) h K₀
    suffices hle : (Λ.unitization N).gammaFiltration (K₀.comap (fstHom R I)) n ≤
        squareZeroIdeal Λ N h K₀ n from
      (mem_squareZeroIdeal.1 (hle (mem_nonUnitalGammaFiltration.1 hx))).2
    refine gammaFiltration_le_iff.2 fun l hl hn => ?_
    have hprod := SetLike.list_prod_map_mem_graded (A := squareZeroIdeal Λ N h K₀) l Prod.fst
      (fun p => (Λ.unitization N).gamma.lambda p.1 p.2) fun p hp => ?_
    · rw [mem_squareZeroIdeal] at hprod ⊢
      exact ⟨gammaFiltration_antitone hn hprod.1, Submodule.span_mono
        (by rintro _ ⟨i, j, hij, hy⟩; exact ⟨i, j, hn.trans hij, hy⟩) hprod.2⟩
    · rw [gamma_unitization, mem_squareZeroIdeal]
      have hp₀ : p.2.fst ∈ K₀ := by simpa using (hl p hp).2
      refine ⟨by simpa using gamma_lambda_mem_gammaFiltration hp₀ p.1, ?_⟩
      rw [snd_unitization_lambda]
      refine sum_mem fun q hq => ?_
      exact Submodule.subset_span ⟨q.1, q.2, (mem_antidiagonal.1 hq).ge, _,
        gamma_lambda_mem_gammaFiltration hp₀ q.1, _, rfl⟩
  · rintro _ ⟨i, j, hn, a, ha, x, rfl⟩
    refine nonUnitalGammaFiltration_antitone hn (smul_mem_nonUnitalGammaFiltration ?_ ha
      (gamma_lambda_mem_nonUnitalGammaFiltration (by simp)))
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    simpa using hb

end PreLambdaStructure

/-! ### The operations on the graded quotients -/

namespace NonUnitalPreLambdaStructure.IsSpecialOver

variable {Λ : PreLambdaStructure R} {N : NonUnitalPreLambdaStructure I}
  {K : Ideal (Unitization R I)} {k n : ℕ} {x : I}

/-- **The Adams operations on the graded quotients of a nonunital λ-algebra**: `ψᵏ x ≡ kⁿ x` modulo
`Fⁿ⁺¹ I` for `x ∈ Fⁿ I`, if `ψᵏ` is the identity of `R ⊕ I` modulo `F¹`. -/
theorem adams_sub_pow_smul_mem_nonUnitalGammaFiltration
    (h : N.IsSpecialOver Λ)
    (hK : ∀ z, (Λ.unitization N).adams k z - z ∈ (Λ.unitization N).gammaFiltration K 1)
    (hx : x ∈ Λ.nonUnitalGammaFiltration N K n) :
    N.adams k x - k ^ n • x ∈ Λ.nonUnitalGammaFiltration N K (n + 1) := by
  have hspecial := isSpecialOver_iff_unitization.1 h
  simpa [nsmul_eq_mul] using hspecial.adams_sub_pow_mul_mem_gammaFiltration hK hx

/-- **The λ-operations preserve the filtration of a nonunital λ-algebra**: `λᵏ x ∈ Fⁿ I` for
`x ∈ Fⁿ I`. -/
theorem lambda_mem_nonUnitalGammaFiltration
    (h : N.IsSpecialOver Λ) (hx : x ∈ Λ.nonUnitalGammaFiltration N K n) (k : ℕ) :
    N.lambda k x ∈ Λ.nonUnitalGammaFiltration N K n := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hspecial := isSpecialOver_iff_unitization.1 h
  rw [PreLambdaStructure.mem_nonUnitalGammaFiltration, ← Λ.unitization_lambda_inr N hk]
  exact (hspecial.isLambdaIdeal_gammaFiltration K n).lambda_mem hk hx

/-- **The λ-operations on the graded quotients of a nonunital λ-algebra**: for `n ≥ 1`,
`λᵏ x ≡ (-1)ᵏ⁺¹ kⁿ⁻¹ x` modulo `Fⁿ⁺¹ I` for `x ∈ Fⁿ I`, if `ψᵏ` is the identity of `R ⊕ I` modulo
`F¹`. -/
theorem lambda_sub_neg_one_pow_mul_pow_smul_mem_nonUnitalGammaFiltration
    (h : N.IsSpecialOver Λ)
    (hK : ∀ z, (Λ.unitization N).adams k z - z ∈ (Λ.unitization N).gammaFiltration K 1)
    (hn : n ≠ 0) (hx : x ∈ Λ.nonUnitalGammaFiltration N K n) :
    N.lambda k x - ((-1) ^ (k + 1) * k ^ (n - 1) : ℤ) • x ∈
      Λ.nonUnitalGammaFiltration N K (n + 1) := by
  have hspecial := isSpecialOver_iff_unitization.1 h
  rcases eq_or_ne k 0 with rfl | hk
  · -- the congruence for `λ⁰ 0 = 1` in `R ⊕ I` shows that `Fⁿ⁺¹` is the whole ring
    have h1 : 1 ∈ (Λ.unitization N).gammaFiltration K (n + 1) := by
      simpa using
        hspecial.lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration hK hn (zero_mem _)
    rw [PreLambdaStructure.mem_nonUnitalGammaFiltration, (Ideal.eq_top_iff_one _).2 h1]
    exact Submodule.mem_top
  simpa [zsmul_eq_mul, Λ.unitization_lambda_inr N hk] using
    hspecial.lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration hK hn hx

/-- **The γ-operations on the graded quotients of a nonunital λ-algebra**: for `n ≥ 1`,
`γᵏ x ≡ (-1)ᵏ⁺¹ (k - 1)! S(n, k) x` modulo `Fⁿ⁺¹ I` for `x ∈ Fⁿ I`, where `S(n, k)` is the Stirling
number of the second kind, if every `ψʲ`, `j ≥ 1`, is the identity of `R ⊕ I` modulo `F¹`. -/
theorem
    gamma_lambda_sub_neg_one_pow_mul_factorial_mul_stirlingSecond_smul_mem_nonUnitalGammaFiltration
    (h : N.IsSpecialOver Λ)
    (hK : ∀ j ≠ 0, ∀ z,
      (Λ.unitization N).adams j z - z ∈ (Λ.unitization N).gammaFiltration K 1)
    (hn : n ≠ 0) (hx : x ∈ Λ.nonUnitalGammaFiltration N K n) :
    N.gamma.lambda k x - ((-1) ^ (k + 1) * ((k - 1).factorial * n.stirlingSecond k) : ℤ) • x ∈
      Λ.nonUnitalGammaFiltration N K (n + 1) := by
  have hspecial := isSpecialOver_iff_unitization.1 h
  rcases eq_or_ne k 0 with rfl | hk
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    simp
  simpa [zsmul_eq_mul, Λ.gamma.unitization_lambda_inr N.gamma hk] using
    hspecial.gamma_lambda_sub_neg_one_pow_mul_factorial_mul_stirlingSecond_mul_mem_gammaFiltration
      hK hk hn hx

/-- **The operation `γⁿ` on the `n`th graded quotient of a nonunital λ-algebra**: for `n ≥ 1`,
`γⁿ x ≡ (-1)ⁿ⁺¹ (n - 1)! x` modulo `Fⁿ⁺¹ I` for `x ∈ Fⁿ I`, if every `ψʲ`, `j ≥ 1`, is the identity
of `R ⊕ I` modulo `F¹`. -/
theorem gamma_lambda_self_sub_neg_one_pow_mul_factorial_smul_mem_nonUnitalGammaFiltration
    (h : N.IsSpecialOver Λ)
    (hK : ∀ j ≠ 0, ∀ z,
      (Λ.unitization N).adams j z - z ∈ (Λ.unitization N).gammaFiltration K 1)
    (hn : n ≠ 0) (hx : x ∈ Λ.nonUnitalGammaFiltration N K n) :
    N.gamma.lambda n x - ((-1) ^ (n + 1) * (n - 1).factorial : ℤ) • x ∈
      Λ.nonUnitalGammaFiltration N K (n + 1) := by
  simpa [Nat.stirlingSecond_self] using
    gamma_lambda_sub_neg_one_pow_mul_factorial_mul_stirlingSecond_smul_mem_nonUnitalGammaFiltration
      (k := n) h hK hn hx

end NonUnitalPreLambdaStructure.IsSpecialOver

end TauCeti
