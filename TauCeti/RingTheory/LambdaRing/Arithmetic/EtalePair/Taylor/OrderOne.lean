/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Hom
public import TauCeti.RingTheory.Etale.HabiroRing.OrderOne
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Taylor.Comparison
import TauCeti.Data.Nat.Factorization.Cofactor
import TauCeti.RingTheory.AdjoinRoot.RegularSequence
import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Taylor.Local
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.LocalDetection
import TauCeti.RingTheory.PowerSeries.Adic.CompletionMap
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# The Taylor equalizer at `q = 1`

Let `(A, R)` be a pair of a perfectly covered `Λ`-ring and an étale algebra. Its Taylor equalizer
`H_{R/A}` (`TauCeti.EtaleLambdaPair.taylorEqualizer`), which models the relative Habiro ring,
contains the element `q` (`TauCeti.EtaleLambdaPair.taylorEqualizer.q`) with components
`ζ_n + (q - ζ_n)`. In order `1` the coefficient ring `R^(1)[X]/(Φ_1)` is `R`, so the component of
order `1` of an element is a power series over `R` in `X = q - 1`. This gives a homomorphism of
`A`-algebras

`c : H_{R/A} → R⟦X⟧`, with `c(q) = 1 + X`

(`TauCeti.EtaleLambdaPair.taylorEqualizer.taylorOne`), natural in the pair. This file shows that `c`
is the completion of `H_{R/A}` at the ideal `(q - 1)`:

* `q - 1` is a nonzerodivisor, and so is `q ^ n - 1` for every `n ≠ 0`;
* the kernel of `f ↦ f_1(0)` is the ideal `(q - 1)`, and more generally `(q - 1) ^ k` divides `f`
  exactly when `X ^ k` divides `c(f)`;
* the map `H_{R/A} → R`, `f ↦ f_1(0)`, is surjective.

So `H_{R/A} / (q - 1) ≃ R`, and `c` induces an isomorphism of `A`-algebras from the `(q - 1)`-adic
completion of `H_{R/A}` onto `R⟦X⟧`. The map `c` itself is not injective in general: it is not if a
prime `ℓ` is invertible in `R ≠ 0`, as then no equation relates the orders divisible by `ℓ` to the
others. For the pair `(ℤ, R)` it is the completion map of the arithmetic Habiro ring of `R`.

For the kernel, let `f_1(0) = 0`, let `p` be a prime and `d` an order prime to `p`. The components
of orders `p ^ v d` of `f` come from one element `x` of the completion of `(R^(d))^_p[q]` at all
cyclotomic polynomials, and `x` vanishes at `q = 1`: either `d = 1`, or `x` can be chosen to vanish
outside the chain of `d`. So `q - 1` divides `x`, hence every component of `f` over the `p`-adic
completions, and this divisibility can be tested there.

For the surjectivity, let `r : R`. By approximation at precision `2` it is enough to find, for every
prime `p`, an element of the completion of `R^_p[q]` with value `r` at `q = 1`, and a constant does
this.

## Main definitions

* `TauCeti.EtaleLambdaPair.twistAdjoinRootCyclotomicOneEquiv P`: the isomorphism
  `R^(1)[X]/(Φ_1) ≃ₐ[A] R`.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.taylorOne P`: the map `c : H_{R/A} →ₐ[A] R⟦X⟧`.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.quotientSpanQSubOneEquiv P`: the isomorphism
  `H_{R/A} / (q - 1) ≃ₐ[A] R`.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.completionQSubOneEquiv P`: the isomorphism of
  `A`-algebras from the `(q - 1)`-adic completion of `H_{R/A}` onto `R⟦X⟧`.

## Main results

* `TauCeti.EtaleLambdaPair.taylorEqualizer.taylorOne_q`,
  `TauCeti.EtaleLambdaPair.taylorEqualizer.taylorOne_map`: the value at `q`, and naturality.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.taylorOne_ofCycloCompletion`,
  `TauCeti.EtaleLambdaPair.taylorEqualizer.taylorOne_arithmeticHabiroRingEquiv`: comparison with the
  Taylor expansion at `q = 1` on the completion of `A[q]`, and with the arithmetic Habiro ring.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.taylorOne_eq_zero_iff_taylor_one_eq_zero`,
  `TauCeti.EtaleLambdaPair.taylorEqualizer.taylorOne_eq_zero_iff`: the kernel of `c`.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.q_sub_one_pow_dvd_iff`,
  `TauCeti.EtaleLambdaPair.taylorEqualizer.constantCoeff_taylorOne_surjective`: divisibility by
  powers of `q - 1`, and surjectivity of the value at `q = 1`.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.quotientSpanQSubOneEquiv_quotientMap`,
  `TauCeti.EtaleLambdaPair.taylorEqualizer.completionQSubOneEquiv_mapₐ`: the two isomorphisms are
  natural in the pair.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.not_injective_taylorOne`: the map `c` is not injective if
  a prime is invertible in `R ≠ 0`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §1.1, paragraph 1.4,
  p. 4, and §2.2, proof of Lemma 2.12, p. 18. The proofs here use only the gluing equations.
-/

public section

noncomputable section

open CategoryTheory Ideal Polynomial

universe u

namespace TauCeti.EtaleLambdaPair

section

variable (P : EtaleLambdaPair.{u, u}) {Q : EtaleLambdaPair.{u, u}}

/-! ### The coefficient ring of order one -/

/-- The coefficient ring `R^(1)[X]/(Φ_1)` of order `1` is `R`. -/
def twistAdjoinRootCyclotomicOneEquiv :
    AdjoinRoot (cyclotomic ((1 : ℕ+) : ℕ) (P.Twist 1)) ≃ₐ[P.base] P.alg :=
  ((adjoinRootCyclotomicOneEquiv (P.Twist 1) PNat.one_coe).restrictScalars P.base).trans
    (twistOneEquiv P)

theorem twistAdjoinRootCyclotomicOneEquiv_apply
    (x : AdjoinRoot (cyclotomic ((1 : ℕ+) : ℕ) (P.Twist 1))) :
    twistAdjoinRootCyclotomicOneEquiv P x =
      twistOneEquiv P (adjoinRootCyclotomicOneEquiv (P.Twist 1) PNat.one_coe x) :=
  (rfl)

-- The next four lemmas are not `simp` lemmas: `simp` first rewrites the index `((1 : ℕ+) : ℕ)` of
-- the ring in their left-hand sides to `1`, so that they would not apply.

/-- The isomorphism sends the class of `X`, the root of `Φ_1`, to `1`. -/
theorem twistAdjoinRootCyclotomicOneEquiv_root :
    twistAdjoinRootCyclotomicOneEquiv P (AdjoinRoot.root _) = 1 := by
  rw [twistAdjoinRootCyclotomicOneEquiv_apply, adjoinRootCyclotomicOneEquiv_root, map_one]

/-- On `R^(1)` the isomorphism is `twistOneEquiv P`, that is `a ⊗ r ↦ a • r`. -/
theorem twistAdjoinRootCyclotomicOneEquiv_of (x : P.Twist 1) :
    twistAdjoinRootCyclotomicOneEquiv P (AdjoinRoot.of _ x) = twistOneEquiv P x := by
  rw [twistAdjoinRootCyclotomicOneEquiv_apply, adjoinRootCyclotomicOneEquiv_of]

/-- The inverse of the isomorphism sends `r` to the class of the constant `1 ⊗ r`. -/
theorem twistAdjoinRootCyclotomicOneEquiv_symm_apply (r : P.alg) :
    (twistAdjoinRootCyclotomicOneEquiv P).symm r = AdjoinRoot.of _ (TensorAlong.tmul 1 r) := by
  rw [AlgEquiv.symm_apply_eq, twistAdjoinRootCyclotomicOneEquiv_of, twistOneEquiv_tmul, one_smul]

variable {P} in
/-- The isomorphism of the coefficient ring of order `1` with `R` is natural in the pair. -/
theorem twistAdjoinRootCyclotomicOneEquiv_map (φ : P ⟶ Q)
    (x : AdjoinRoot (cyclotomic ((1 : ℕ+) : ℕ) (P.Twist 1))) :
    twistAdjoinRootCyclotomicOneEquiv Q
        (AdjoinRoot.map (twistMap φ 1) _ _ (map_cyclotomic ((1 : ℕ+) : ℕ) _).symm.dvd x) =
      φ.alg (twistAdjoinRootCyclotomicOneEquiv P x) := by
  rw [twistAdjoinRootCyclotomicOneEquiv_apply, adjoinRootCyclotomicOneEquiv_map,
    twistOneEquiv_twistMap, twistAdjoinRootCyclotomicOneEquiv_apply]

end

namespace taylorEqualizer

variable (P : EtaleLambdaPair.{u, u}) {Q : EtaleLambdaPair.{u, u}}

/-! ### The element `q - 1` -/

/-- `q ^ n - 1` is a nonzerodivisor of the Taylor equalizer for every `n ≠ 0`. -/
theorem isRegular_q_pow_sub_one {n : ℕ} (hn : n ≠ 0) : IsRegular (q P ^ n - 1) := by
  refine isRegular_iff_mem_nonZeroDivisors.2 <| mem_nonZeroDivisors_of_injective
    (f := P.taylorEqualizer.val) Subtype.val_injective ?_
  rw [← isRegular_iff_mem_nonZeroDivisors]
  convert TaylorProduct.isRegular_pi_X_add_C_root_pow_sub_one P.Twist hn using 1
  funext m
  rw [← taylor_q, ← map_pow, ← map_one (taylor (P := P) m), ← map_sub, taylor_apply,
    Subalgebra.val_apply]

/-- A morphism of pairs maps the ideal `(q - 1)` into the ideal `(q - 1)`. -/
theorem span_q_sub_one_le_comap_map (φ : P ⟶ Q) :
    span {q P - 1} ≤ (span {q Q - 1}).comap (map φ) := by
  rw [span_singleton_le_iff_mem, mem_comap, map_sub, map_q, map_one]
  exact mem_span_singleton_self _

/-- The inclusion `span_q_sub_one_le_comap_map` for the underlying homomorphism of `ℤ`-algebras, as
needed for the map of completions in `completionQSubOneEquiv_mapₐ`. -/
theorem span_q_sub_one_le_comap_toIntAlgHom'_map (φ : P ⟶ Q) :
    span {q P - 1} ≤ (span {q Q - 1}).comap (map φ).toIntAlgHom' := fun x hx ↦ by
  rw [mem_comap, RingHom.coe_coe, RingHom.toIntAlgHom'_apply]
  exact span_q_sub_one_le_comap_map P φ hx

/-! ### The completion map -/

/-- **The `q - 1` completion map** `c : H_{R/A} → R⟦X⟧`, with `X = q - 1`: the component of order
`1`, where the coefficients are read in `R` through `R^(1)[X]/(Φ_1) ≃ R`. It is the completion of
the Taylor equalizer at `(q - 1)`, see `completionQSubOneEquiv`. -/
def taylorOne : P.taylorEqualizer →ₐ[P.base] PowerSeries P.alg :=
  (PowerSeries.mapAlgHom (twistAdjoinRootCyclotomicOneEquiv P).toAlgHom).comp (taylor 1)

variable {P}

/-- The coefficients of `c(f)` are those of the component of order `1` of `f`. -/
theorem coeff_taylorOne (f : P.taylorEqualizer) (k : ℕ) :
    PowerSeries.coeff k (taylorOne P f) =
      twistAdjoinRootCyclotomicOneEquiv P (PowerSeries.coeff k (taylor 1 f)) := by
  rw [taylorOne, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    RingHom.coe_coe, AlgEquiv.coe_toAlgHom]

/-- The value `f_1(0)` of `f` at `q = 1` is the constant coefficient of `c(f)`. -/
theorem constantCoeff_taylorOne (f : P.taylorEqualizer) :
    PowerSeries.constantCoeff (taylorOne P f) =
      twistAdjoinRootCyclotomicOneEquiv P (PowerSeries.constantCoeff (taylor 1 f)) := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorOne]

/-- The kernel of the completion map consists of the elements whose component of order `1` is
zero. -/
theorem taylorOne_eq_zero_iff_taylor_one_eq_zero {f : P.taylorEqualizer} :
    taylorOne P f = 0 ↔ taylor 1 f = 0 := by
  simp only [PowerSeries.ext_iff, coeff_taylorOne, map_zero, EmbeddingLike.map_eq_zero_iff]

/-- On the image of the completion of `A[q]` at all cyclotomic polynomials, the completion map is
the Taylor expansion at `q = 1`. -/
@[simp]
theorem taylorOne_ofCycloCompletion (x : CycloCompletion P.base {n | 0 < n}) :
    taylorOne P (ofCycloCompletion P x) =
      CycloCompletion.taylorAt (S := {n | 0 < n}) Nat.one_pos (1 : P.alg) (by simp) x := by
  have h := CycloCompletion.taylorAt_algHom_apply (S := {n | 0 < n}) (1 : ℕ+).pos
    (aeval_root_cyclotomic P.base (P.Twist 1) ((1 : ℕ+) : ℕ))
    (twistAdjoinRootCyclotomicOneEquiv P).toAlgHom x
  simp only [AlgEquiv.coe_toAlgHom, twistAdjoinRootCyclotomicOneEquiv_root] at h
  refine Eq.trans ?_ h.symm
  ext k
  rw [coeff_taylorOne, taylor_ofCycloCompletion, PowerSeries.coeff_map,
    RingHom.coe_coe, AlgEquiv.coe_toAlgHom]

variable (P) in
/-- The normalization `X = q - 1` of the completion map. -/
@[simp]
theorem taylorOne_q : taylorOne P (q P) = 1 + PowerSeries.X := by
  rw [← ofCycloCompletion_fromPoly_X, taylorOne_ofCycloCompletion,
    CycloCompletion.taylorAt_fromPoly]
  simp [add_comm]

variable (P) in
private theorem taylorOne_q_sub_one : taylorOne P (q P - 1) = PowerSeries.X := by
  rw [map_sub, taylorOne_q, map_one, add_sub_cancel_left]

/-- **Naturality of the completion map** in the pair. -/
@[simp]
theorem taylorOne_map (φ : P ⟶ Q) (f : P.taylorEqualizer) :
    taylorOne Q (map φ f) = PowerSeries.map φ.alg (taylorOne P f) := by
  ext k
  simp only [coeff_taylorOne, taylor_map, taylorFactorMap_apply, PowerSeries.coeff_map,
    twistAdjoinRootCyclotomicOneEquiv_map]

/-- If a prime `ℓ` is invertible in the nonzero ring `R`, the completion map is not injective. -/
theorem not_injective_taylorOne [Nontrivial P.alg] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (h : IsUnit (ℓ : P.alg)) : ¬Function.Injective (taylorOne P) := by
  -- The map kills the idempotent which is `1` in the orders divisible by `ℓ` and `0` in the others.
  lift ℓ to ℕ+ using hℓ.out.pos
  let e (n : ℕ+) : P.TaylorFactor n := if (ℓ : ℕ) ∣ n then 1 else 0
  have he : e ∈ P.taylorEqualizer := mem_taylorEqualizer_iff.2 fun p hp m n hn ↦ by
    obtain rfl | hne := eq_or_ne (ℓ : ℕ) p
    · -- The equations at `ℓ` are empty, since `ℓ` is invertible in the twists of `R`.
      have := subsingleton_powerSeries_adjoinRoot_cyclotomic_adicCompletion
        (R := P.Twist m) (by simpa using h.map (TensorAlong.includeRightRingHom _ P.alg)) n
      exact Subsingleton.elim _ _
    · have hdvd : (ℓ : ℕ) ∣ n ↔ (ℓ : ℕ) ∣ m := by
        rw [hn, ((Nat.coprime_primes hℓ.out hp.out).2 hne).dvd_mul_left]
      simp only [e, hdvd]
      split_ifs <;> simp
  intro hinj
  have h0 : (⟨e, he⟩ : P.taylorEqualizer) = 0 := hinj <| by
    rw [map_zero, taylorOne_eq_zero_iff_taylor_one_eq_zero, taylor_apply]
    exact ite_eq_right (by simpa using hℓ.out.ne_one)
  -- Its component of order `ℓ` is `1`, in a nonzero ring.
  have := (AdjoinRoot.nontrivial_iff_of_monic (cyclotomic.monic (ℓ : ℕ) (P.Twist ℓ))).2
    (Polynomial.degree_cyclotomic_pos _ _ ℓ.pos)
  have h1 := congrArg (taylor ℓ) h0
  rw [taylor_apply, map_zero] at h1
  exact one_ne_zero ((ite_eq_left dvd_rfl).symm.trans h1)

/-! ### Elements which vanish at `q = 1` -/

/-- Let `f` be an element of the Taylor equalizer with `f_1(0) = 0`, let `p` be a prime and `m` an
order. Over the `p`-adic completion of `R^(m)` the component of order `m` of `f` is divisible by
`q - 1`. -/
private theorem q_sub_one_dvd_map_taylor {f : P.taylorEqualizer}
    (hf : PowerSeries.constantCoeff (taylor 1 f) = 0) (p : ℕ) [hp : Fact p.Prime] (m : ℕ+) :
    PowerSeries.X + PowerSeries.C (AdjoinRoot.root _) - 1 ∣
      PowerSeries.map (AdjoinRoot.map (algebraMap (P.Twist m) (P.TwistCompletion p m)) _ _
        (map_cyclotomic (m : ℕ) _).symm.dvd) (taylor m f) := by
  obtain ⟨v, d, hd, h⟩ := m.exists_eq_pow_mul_and_not_dvd hp.out.ne_one
  obtain ⟨x, hx, hx0⟩ := exists_taylorAt_eq_taylorLocal p f.property hd
  -- The element `x` vanishes at `q = 1`, so it is a multiple of `q - 1`.
  have h1 : PowerSeries.constantCoeff (CycloCompletion.taylorAt (1 : ℕ+).pos _
      (aeval_root_cyclotomic (P.TwistCompletion p d) (P.TwistCompletion p d) ((1 : ℕ+) : ℕ)) x) =
        0 := by
    by_cases h1 : ∃ v, ((1 : ℕ+) : ℕ) = p ^ v * d
    · obtain ⟨w, hw⟩ := h1
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hf ⊢
      rw [hx w 1 hw, coeff_taylorLocal, ← taylor_apply, hf, map_zero]
    · rw [hx0 1 h1, map_zero]
  rw [CycloCompletion.constantCoeff_taylorAt, CycloCompletion.evalRoot_root_eq_zero_iff_dvd] at h1
  obtain ⟨y, rfl⟩ := h1
  -- Untwist the divisibility of the image under the local Taylor map.
  let e : P.TwistCompletion p d →+* P.TwistCompletion p m := (P.twistFrobeniusEquiv p h).symm
  let j := AdjoinRoot.map e _ _ (map_cyclotomic (m : ℕ) e).symm.dvd
  have hj : j.comp (P.taylorLocalCoeff p h) = AdjoinRoot.map
      (algebraMap (P.Twist m) (P.TwistCompletion p m)) _ _
        (map_cyclotomic (m : ℕ) _).symm.dvd := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ ?_) ?_
    · simp [j, e]
    · simp [j]
  have key := congrArg (PowerSeries.map j) (hx v m h)
  simp only [taylorLocal_apply, ← RingHom.comp_apply, ← PowerSeries.map_comp, hj] at key
  simp only [map_mul, CycloCompletion.taylorAt_fromPoly] at key
  rw [taylor_apply, ← key]
  refine Dvd.intro _ (congrArg (· * _) ?_)
  simp [j]

/-- **Divisibility by `q - 1`.** The elements of the Taylor equalizer which vanish at `q = 1` are
the multiples of `q - 1`. -/
theorem q_sub_one_dvd_iff {f : P.taylorEqualizer} :
    q P - 1 ∣ f ↔ PowerSeries.constantCoeff (taylorOne P f) = 0 := by
  refine ⟨fun ⟨g, hg⟩ ↦ by simp [hg], fun h ↦ ?_⟩
  have h1 : PowerSeries.constantCoeff (taylor 1 f) = 0 := by
    rwa [constantCoeff_taylorOne, EmbeddingLike.map_eq_zero_iff] at h
  have hdvd (m : ℕ+) : taylor m (q P - 1) ∣ taylor m f := by
    rw [map_sub, map_one, taylor_q]
    refine CycloCompletion.X_add_C_root_sub_one_dvd_of_forall_adicCompletion
      (fun hm ↦ ?_) fun p ↦ ?_
    · obtain rfl : m = 1 := PNat.eq hm
      exact h1
    · have : Fact (p : ℕ).Prime := ⟨p.property⟩
      exact q_sub_one_dvd_map_taylor h1 p m
  choose g hg using hdvd
  refine ⟨⟨g, mem_taylorEqualizer_iff.2 fun p _ m n hn ↦ ?_⟩, ext fun m ↦ ?_⟩
  · -- The quotients are glued, as `q - 1` is regular on the ring where they are compared.
    have hreg : IsRegular (P.taylorExtend p hn (taylor m (q P - 1))) := by
      have h := PowerSeries.isRegular_X_add_C_pow_sub_one
        (c := cyclotomicTransition (P.TwistCompletion p m) (Dvd.intro_left p hn.symm)
          (AdjoinRoot.root (cyclotomic (m : ℕ) _)))
        (by rw [← map_pow, root_adjoinRoot_cyclotomic_pow_eq_one, map_one])
        ((cyclotomic.monic _ _).isRegular_natCast_adjoinRoot m.ne_zero) (one_dvd _)
      simpa using h
    refine hreg.left ?_
    dsimp only
    rw [← map_mul, ← hg, taylorExtend_taylor_eq_taylorFrobenius_taylor,
      taylorExtend_taylor_eq_taylorFrobenius_taylor, ← map_mul, ← hg]
  · rw [map_mul, hg, taylor_apply m ⟨g, _⟩]

/-! ### Every element of `R` is a value at `q = 1` -/

/-- **Every element of `R` is a value at `q = 1`**: the map `f ↦ f_1(0)` from the Taylor equalizer
to `R` is surjective. -/
theorem constantCoeff_taylorOne_surjective :
    Function.Surjective (PowerSeries.constantCoeff.comp
      (taylorOne P : P.taylorEqualizer →+* PowerSeries P.alg)) := by
  intro r
  let a (n : ℕ+) : AdjoinRoot (cyclotomic (n : ℕ) (P.Twist n)) :=
    AdjoinRoot.of _ (TensorAlong.tmul 1 r)
  -- At precision `2` only the constant coefficient in order `1` matters.
  obtain ⟨g, hg, h⟩ := (exists_mem_taylorEqualizer_sub_mem_weightIdeal_iff (P := P) (N := 2)
    (f := fun n ↦ PowerSeries.C (a n))).2 fun p hp d hd ↦ by
      have key {v : ℕ} {m : ℕ+} {k : ℕ} (h : (m : ℕ) = p ^ v * d) (hk : (m : ℕ) * (k + 1) < 2) :
          m = 1 ∧ d = 1 ∧ v = 0 ∧ k = 0 := by
        have h1 : (m : ℕ) = 1 := by nlinarith [m.pos]
        have h2 : k = 0 := by nlinarith [m.pos]
        rw [h1, eq_comm, mul_eq_one, Nat.pow_eq_one, or_iff_right hp.out.ne_one] at h
        exact ⟨PNat.eq h1, PNat.eq h.2, h.1, h2⟩
      by_cases hd1 : d = 1
      · subst hd1
        refine ⟨algebraMap _ _ (P.twistFrobeniusEquiv p (n := 1) (v := 0)
          (by rw [pow_zero, one_mul])
          (algebraMap (P.Twist 1) _ (TensorAlong.tmul 1 r))), fun v m h k hk ↦ ?_⟩
        obtain ⟨rfl, -, rfl, rfl⟩ := key h hk
        simp only [AlgHom.commutes, PowerSeries.algebraMap_apply, coeff_taylorLocal,
          PowerSeries.coeff_zero_C, a, taylorLocalCoeff_of, AdjoinRoot.algebraMap_eq]
      · exact ⟨0, fun v m h k hk ↦ absurd (key h hk).2.1 hd1⟩
  refine ⟨⟨g, hg⟩, ?_⟩
  have h2 := PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1 h 1 0 (by simp)
  rw [Pi.sub_apply, map_sub, sub_eq_zero, PowerSeries.coeff_zero_C,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at h2
  simp only [RingHom.comp_apply, RingHom.coe_coe, constantCoeff_taylorOne, taylor_apply, h2, a,
    twistAdjoinRootCyclotomicOneEquiv_of, twistOneEquiv_tmul, one_smul]

/-! ### The quotient by `q - 1` and the completion at `q - 1` -/

/-- Divisibility by a power of `q - 1` in the Taylor equalizer can be read off from the component of
order `1`. -/
theorem q_sub_one_pow_dvd_iff {f : P.taylorEqualizer} {k : ℕ} :
    (q P - 1) ^ k ∣ f ↔ PowerSeries.X ^ k ∣ taylorOne P f :=
  (PowerSeries.X_pow_dvd_apply_iff_pow_dvd (taylorOne_q_sub_one P) fun _ ↦ q_sub_one_dvd_iff.2).symm

/-- The kernel of the completion map consists of the elements which are divisible by every power of
`q - 1`. -/
theorem taylorOne_eq_zero_iff {f : P.taylorEqualizer} :
    taylorOne P f = 0 ↔ ∀ k, (q P - 1) ^ k ∣ f :=
  PowerSeries.apply_eq_zero_iff_forall_pow_dvd (taylorOne_q_sub_one P) fun _ ↦ q_sub_one_dvd_iff.2

variable (P)

/-- The kernel of `f ↦ f_1(0)` is the ideal generated by `q - 1`. -/
theorem ker_constantCoeff_comp_taylorOne :
    RingHom.ker (PowerSeries.constantCoeff.comp
      (taylorOne P : P.taylorEqualizer →+* PowerSeries P.alg)) = span {q P - 1} :=
  PowerSeries.ker_constantCoeff_comp_eq_span (by rw [RingHom.coe_coe, taylorOne_q_sub_one])
    fun f hf ↦ q_sub_one_dvd_iff.2 (by rwa [RingHom.coe_coe] at hf)

/-- **The quotient by `q - 1`.** The value at `q = 1` is an isomorphism `H_{R/A} / (q - 1) ≃ R` of
`A`-algebras. -/
def quotientSpanQSubOneEquiv : (P.taylorEqualizer ⧸ span {q P - 1}) ≃ₐ[P.base] P.alg :=
  PowerSeries.quotientSpanEquivOfMapEqX (taylorOne_q_sub_one P) (fun _ ↦ q_sub_one_dvd_iff.2)
    constantCoeff_taylorOne_surjective

@[simp]
theorem quotientSpanQSubOneEquiv_mk (f : P.taylorEqualizer) :
    quotientSpanQSubOneEquiv P (Ideal.Quotient.mk _ f) =
      PowerSeries.constantCoeff (taylorOne P f) := by
  rw [quotientSpanQSubOneEquiv, PowerSeries.quotientSpanEquivOfMapEqX_mk]

/-- The inverse of `H_{R/A} / (q - 1) ≃ R` sends the value of `f` at `q = 1` to the class of
`f`. -/
@[simp]
theorem quotientSpanQSubOneEquiv_symm_constantCoeff_taylorOne (f : P.taylorEqualizer) :
    (quotientSpanQSubOneEquiv P).symm (PowerSeries.constantCoeff (taylorOne P f)) =
      Ideal.Quotient.mk _ f := by
  rw [← quotientSpanQSubOneEquiv_mk, AlgEquiv.symm_apply_apply]

/-- **The `(q - 1)`-adic completion of the Taylor equalizer.** The component of order `1` induces an
isomorphism of `A`-algebras from the `(q - 1)`-adic completion of `H_{R/A}` onto `R⟦X⟧`, with
`X = q - 1`. -/
def completionQSubOneEquiv :
    AdicCompletion (span {q P - 1}) P.taylorEqualizer ≃ₐ[P.base] PowerSeries P.alg :=
  PowerSeries.completionEquivOfMapEqX (taylorOne_q_sub_one P) (fun _ ↦ q_sub_one_dvd_iff.2)
    constantCoeff_taylorOne_surjective

/-- On the Taylor equalizer the isomorphism is the map `c`. -/
@[simp]
theorem completionQSubOneEquiv_algebraMap (f : P.taylorEqualizer) :
    completionQSubOneEquiv P (algebraMap _ _ f) = taylorOne P f := by
  rw [completionQSubOneEquiv, PowerSeries.completionEquivOfMapEqX_algebraMap]

/-- The completion map followed by the inverse of the isomorphism is the canonical map from the
Taylor equalizer to its completion. -/
@[simp]
theorem completionQSubOneEquiv_symm_taylorOne (f : P.taylorEqualizer) :
    (completionQSubOneEquiv P).symm (taylorOne P f) = algebraMap _ _ f := by
  rw [← completionQSubOneEquiv_algebraMap, AlgEquiv.symm_apply_apply]

variable {P} (φ : P ⟶ Q)

/-- The isomorphism `H_{R/A} / (q - 1) ≃ R` is natural in the pair. -/
@[simp]
theorem quotientSpanQSubOneEquiv_quotientMap (x : P.taylorEqualizer ⧸ span {q P - 1}) :
    quotientSpanQSubOneEquiv Q (Ideal.quotientMap _ (map φ) (span_q_sub_one_le_comap_map P φ) x) =
      φ.alg (quotientSpanQSubOneEquiv P x) := by
  rw [quotientSpanQSubOneEquiv, quotientSpanQSubOneEquiv]
  exact PowerSeries.quotientSpanEquivOfMapEqX_quotientMap _ _ _ _ _ _ _ _ (taylorOne_map φ) _ x

/-- The isomorphism of the `(q - 1)`-adic completion of `H_{R/A}` with `R⟦X⟧` is natural in the
pair. The hypothesis `h` holds by `span_q_sub_one_le_comap_toIntAlgHom'_map`. -/
@[simp]
theorem completionQSubOneEquiv_mapₐ
    (h : span {q P - 1} ≤ (span {q Q - 1}).comap (map φ).toIntAlgHom')
    (x : AdicCompletion (span {q P - 1}) P.taylorEqualizer) :
    completionQSubOneEquiv Q (AdicCompletion.mapₐ (map φ).toIntAlgHom' h x) =
      PowerSeries.map φ.alg (completionQSubOneEquiv P x) := by
  rw [completionQSubOneEquiv, completionQSubOneEquiv]
  exact PowerSeries.completionEquivOfMapEqX_mapₐ _ _ _ _ _ _ _ _
    (fun f ↦ by rw [RingHom.toIntAlgHom'_apply, taylorOne_map]) h x

/-! ### Comparison with the arithmetic Habiro ring -/

/-- For the pair `(ℤ, R)` the completion map is that of the arithmetic Habiro ring of `R`. -/
@[simp]
theorem taylorOne_arithmeticHabiroRingEquiv (R : Type) [CommRing R] [Algebra.Etale ℤ R]
    (f : arithmeticHabiroRing R) :
    taylorOne (of ArithmeticLambdaStructure.isPerfectlyCovered_int R)
        (arithmeticHabiroRingEquiv R f) = arithmeticHabiroRing.taylorOne R f := by
  ext k
  -- Express both sides by the coefficients of the component of order `1` of `f`.
  rw [coeff_taylorOne, taylor_arithmeticHabiroRingEquiv, arithmeticHabiroRing.coeff_taylorOne,
    arithmeticHabiroRing.taylor_apply]
  -- The left side is the image of the right side under `r ↦ 1 ⊗ r`, read in `R` again.
  rw [PowerSeries.coeff_map, twistAdjoinRootCyclotomicOneEquiv_apply,
    adjoinRootCyclotomicOneEquiv_map, TensorAlong.includeRightRingHom_apply]
  -- The base of the pair is `ℤ` by definition.
  exact (twistOneEquiv_tmul (of ArithmeticLambdaStructure.isPerfectlyCovered_int R) 1 _).trans
    (one_smul _ _)

end taylorEqualizer

end TauCeti.EtaleLambdaPair
