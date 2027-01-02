/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Algebra.Hom.Pi
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Power series with coefficientwise bounded denominators

Let `K` be an algebra over a commutative ring `D`, let `r ∈ D`, and let `c : Q → K⟦X⟧` be a family
of power series. It has *coefficientwise bounded denominators* if, for each `k`, one power of `r`
carries the coefficients of `X ^ k` in all the series `c x` into the image of `D`. The power may
depend on `k`, whereas `HahnSeries.HasBoundedDenominators` asks for one denominator for all
coefficients of one series.

For a family of maps `c i : Q i → (K i)⟦X⟧`, where `K i` is an algebra over `D i`, one can ask for
denominators in `∏ D i`, that is uniformly in `i`. Under this condition homomorphisms `c i` glue to
a homomorphism from `∏ Q i` to the power series over a ring `K'` between `∏ D i` and `∏ K i` in
which the denominators are invertible. In general such a `K'` is smaller than `∏ K i`, for example
for `D p = ℤ_p`, `K p = ℚ_p` and `K' = (∏ ℤ_p) ⊗ ℚ`.

## Main definitions

* `TauCeti.HasCoeffwiseBoundedDenominators`: coefficientwise bounded denominators.
* `TauCeti.HasCoeffwiseUniformDenominators`: in each degree, one common denominator for the
  coefficients of a family of maps.

## Main results

* `TauCeti.HasCoeffwiseBoundedDenominators.exists_forall_lt`: finitely many coefficients have a
  common bound.
* `TauCeti.hasCoeffwiseBoundedDenominators_map`: series over `D` have no denominators.
* `TauCeti.HasCoeffwiseUniformDenominators.existsUnique_map_comp_eq`: a family with
  uniform denominators comes from a unique homomorphism on the product.
-/

public section

open PowerSeries

namespace TauCeti

variable {Q D K : Type*} [CommRing D] [CommRing K] [Algebra D K]

/-- A map `c : Q → K⟦X⟧` to the power series over a `D`-algebra `K` has denominators
*coefficientwise bounded* by `r : D` if for every `k` a single power of `r` carries the coefficients
of `X ^ k` in all the series `c x` into the image of `D`. The power may depend on `k`, whereas
`HahnSeries.HasBoundedDenominators` asks for one denominator for all coefficients of one series. -/
def HasCoeffwiseBoundedDenominators (r : D) (c : Q → K⟦X⟧) : Prop :=
  ∀ k, ∃ N : ℕ, ∀ x, algebraMap D K r ^ N * coeff k (c x) ∈ (algebraMap D K).range

theorem hasCoeffwiseBoundedDenominators_iff {r : D} {c : Q → K⟦X⟧} :
    HasCoeffwiseBoundedDenominators r c ↔
      ∀ k, ∃ N : ℕ, ∀ x, algebraMap D K r ^ N * coeff k (c x) ∈ (algebraMap D K).range :=
  (Iff.rfl)

/-- The coefficients of `X ^ k` for `k < n` have a common bound, and every larger exponent is again
a bound. -/
theorem HasCoeffwiseBoundedDenominators.exists_forall_lt {r : D} {c : Q → K⟦X⟧}
    (hc : HasCoeffwiseBoundedDenominators r c) (n : ℕ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ k < n, ∀ x,
      algebraMap D K r ^ N * coeff k (c x) ∈ (algebraMap D K).range := by
  choose N hN using hc
  refine ⟨(Finset.range n).sup N, fun M hM k hk x ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le
    ((Finset.le_sup (f := N) (Finset.mem_range.2 hk)).trans hM)
  rw [add_comm, pow_add, mul_assoc, ← map_pow]
  exact mul_mem ⟨_, rfl⟩ (hN k x)

/-- The trivial deformation `D⟦X⟧` has no denominators. -/
theorem hasCoeffwiseBoundedDenominators_map (r : D) :
    HasCoeffwiseBoundedDenominators r (PowerSeries.map (algebraMap D K)) :=
  fun _ ↦ ⟨0, fun _ ↦ by simp⟩

section Uniform

variable {ι : Type*} {Q D K : ι → Type*} [∀ i, CommRing (D i)] [∀ i, CommRing (K i)]
  [∀ i, Algebra (D i) (K i)] {K' : Type*} [CommRing K'] [Algebra (∀ i, D i) K']

/-- A family of maps `c i : Q i → (K i)⟦X⟧` has *coefficientwise uniform denominators* in a
`∏ D i`-algebra `K'` if for every `k` there is an `s ∈ ∏ D i` which is invertible in `K'`, such that
the products of `s i` with the coefficients of `X ^ k` in all series `c i x` come from `D i`. The
denominator `s` is uniform in `i` and `x` but may depend on `k`. For one map and for powers of one
element this is `TauCeti.HasCoeffwiseBoundedDenominators`. -/
def HasCoeffwiseUniformDenominators (D : ι → Type*) [∀ i, CommRing (D i)]
    [∀ i, Algebra (D i) (K i)] (K' : Type*) [CommRing K'] [Algebra (∀ i, D i) K']
    (c : ∀ i, Q i → (K i)⟦X⟧) : Prop :=
  ∀ k, ∃ s : ∀ i, D i, IsUnit (algebraMap (∀ i, D i) K' s) ∧
    ∀ i x, algebraMap (D i) (K i) (s i) * coeff k (c i x) ∈ (algebraMap (D i) (K i)).range

theorem hasCoeffwiseUniformDenominators_iff {c : ∀ i, Q i → (K i)⟦X⟧} :
    HasCoeffwiseUniformDenominators D K' c ↔
      ∀ k, ∃ s : ∀ i, D i, IsUnit (algebraMap (∀ i, D i) K' s) ∧
        ∀ i x, algebraMap (D i) (K i) (s i) * coeff k (c i x) ∈ (algebraMap (D i) (K i)).range :=
  (Iff.rfl)

/-- The trivial deformations `D i⟦X⟧` have no denominators. -/
theorem hasCoeffwiseUniformDenominators_map : HasCoeffwiseUniformDenominators D K'
    fun i ↦ PowerSeries.map (algebraMap (D i) (K i)) :=
  fun _ ↦ ⟨1, by simp, fun _ _ ↦ by simp⟩

/-- **Gluing homomorphisms to power series over a product.** Suppose that `K'` embeds into
`∏ K i`, compatibly with `∏ D i`. If the `c i` have coefficientwise uniform denominators in `K'`,
then there is a unique homomorphism `∏ Q i → K'⟦X⟧` which induces all of them. -/
theorem HasCoeffwiseUniformDenominators.existsUnique_map_comp_eq [∀ i, Semiring (Q i)]
    {c : ∀ i, Q i →+* (K i)⟦X⟧} {φ : ∀ i, K' →+* K i}
    (hc : HasCoeffwiseUniformDenominators D K' fun i ↦ c i) (hφ : Function.Injective (RingHom.pi φ))
    (hφD : ∀ i d, φ i (algebraMap (∀ i, D i) K' d) = algebraMap (D i) (K i) (d i)) :
    ∃! c' : (∀ i, Q i) →+* K'⟦X⟧,
      ∀ i, (PowerSeries.map (φ i)).comp c' = (c i).comp (Pi.evalRingHom Q i) := by
  have hlift (x : ∀ i, Q i) : ∃ f, ∀ i, PowerSeries.map (φ i) f = c i (x i) := by
    choose s hs hsc using hc
    choose d hd using fun k i ↦ hsc k i (x i)
    refine ⟨.mk fun k ↦ ↑(hs k).unit⁻¹ * algebraMap _ K' (d k), fun i ↦ ?_⟩
    ext k
    refine (((hs k).map (φ i)).mul_right_inj).1 ?_
    have := congr(φ i $((hs k).mul_val_inv))
    simp only [map_mul, map_one] at this
    simp only [coeff_map, coeff_mk, map_mul, ← mul_assoc, this]
    simp [hφD, hd]
  have hinj := PowerSeries.pi_map_injective hφ
  -- Regard the given ring homomorphisms as `ℕ`-algebra homomorphisms. `RingHom.toNatAlgHom` does
  -- not apply, as its `ℕ`-algebra structure on `K'⟦X⟧` is not the one of a power series ring.
  let f (i : ι) : K'⟦X⟧ →ₐ[ℕ] (K i)⟦X⟧ :=
    .mk' (PowerSeries.map (φ i)) (by simp [Algebra.smul_def])
  let g (i : ι) : (∀ i, Q i) →ₐ[ℕ] (K i)⟦X⟧ :=
    .mk' ((c i).comp (Pi.evalRingHom Q i)) (by simp [Algebra.smul_def])
  obtain ⟨e, he⟩ := AlgHom.exists_forall_comp_eq_of_injective_pi (π := f) (φ := g)
    (fun x y hxy ↦ hinj (funext fun i ↦ by simpa [f] using congr_fun hxy i))
    (by simpa [f, g] using hlift)
  have he' (i : ι) (x : ∀ i, Q i) : PowerSeries.map (φ i) (e x) = c i (x i) := by
    simpa [f, g] using congr($(he i) x)
  refine ⟨e, fun i ↦ RingHom.ext fun x ↦ by simpa using he' i x, fun e₁ he₁ ↦
    RingHom.ext fun x ↦ hinj (funext fun i ↦ ?_)⟩
  simpa [he'] using congr($(he₁ i) x)

end Uniform

end TauCeti
