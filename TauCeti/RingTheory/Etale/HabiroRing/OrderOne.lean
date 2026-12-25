/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing
import Mathlib.Algebra.Regular.Pi
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.AdjoinRoot
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import TauCeti.RingTheory.AdjoinRoot.RegularSequence
import TauCeti.RingTheory.Etale.HabiroRing.Approximation
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# The arithmetic Habiro ring at `q = 1`

Let `R` be formally étale over `ℤ`. The arithmetic Habiro ring `H_R` contains the element `q` whose
component of order `m` is `ζ_m + x`. In order `1` the algebra `R[X]/(Φ_1)` is `R`, so the component
of order `1` of an element of `H_R` is a power series over `R` in `X = q - 1`. This gives a ring
homomorphism

`c : H_R → R⟦X⟧`, with `c(q) = 1 + X`

(`TauCeti.arithmeticHabiroRing.taylorOne`), which is natural in `R`. If `R` is étale over `ℤ`, this
file shows that `c` is the completion of `H_R` at the ideal `(q - 1)`:

* `q - 1` is a nonzerodivisor of `H_R`, and so is `q ^ n - 1` for every `n ≠ 0`;
* the kernel of `f ↦ f_1(0)` is the ideal `(q - 1)`, and more generally `(q - 1) ^ k` divides `f`
  exactly when `X ^ k` divides `c(f)`;
* the map `H_R → R`, `f ↦ f_1(0)`, is surjective.

So `H_R / (q - 1) ≃ R`, and `c` induces an isomorphism from the `(q - 1)`-adic completion of `H_R`
onto `R⟦X⟧`.

The surjectivity is not obvious, as the constant families do not belong to `H_R` in general: for
`a : R` one needs a family in `H_R` whose component of order `1` has constant coefficient `a`. At
each prime such a family exists over the completion `R̂_p`, because the components of order prime to
`p` can be prescribed, and `TauCeti.exists_mem_arithmeticHabiroRing_sub_mem_weightIdeal_iff` gives
one over `R`.

For the kernel, let `f_1(0) = 0`. Over every `R̂_p` the family `f` is `q - 1` times a glued family.
In order `m ≥ 2` the element `1 - ζ_m` divides the integer `m`, and divisibility by an integer can
be tested in the completions `R̂_p`. So the quotients by `q - 1 = x - (1 - ζ_m)` have coefficients
in `R[X]/(Φ_m)`.

The kernel of `c` consists of the elements which are divisible by all powers of `q - 1`
(`TauCeti.arithmeticHabiroRing.taylorOne_eq_zero_iff`). It is not zero in general: `c` is not
injective if a prime `ℓ` is invertible in the nonzero ring `R`
(`TauCeti.arithmeticHabiroRing.not_injective_taylorOne`). Then no equation relates the orders
divisible by `ℓ` to the others.

## Main definitions

* `TauCeti.arithmeticHabiroRing.q R`: the element `q` of `H_R`.
* `TauCeti.arithmeticHabiroRing.taylorOne R`: the map `c : H_R →+* R⟦X⟧`.
* `TauCeti.arithmeticHabiroRing.quotientSpanQSubOneEquiv R`: the isomorphism `H_R / (q - 1) ≃+* R`.
* `TauCeti.arithmeticHabiroRing.completionQSubOneEquiv R`: the isomorphism from the `(q - 1)`-adic
  completion of `H_R` onto `R⟦X⟧`.

## Main results

* `TauCeti.arithmeticHabiroRing.taylorOne_q`, `TauCeti.arithmeticHabiroRing.taylorOne_map`: the
  value at `q`, and naturality in `R`.
* `TauCeti.arithmeticHabiroRing.not_injective_taylorOne`: `c` is not injective if a prime is
  invertible in `R` and `R` is nonzero.
* `TauCeti.arithmeticHabiroRing.isRegular_q_pow_sub_one`: `q ^ n - 1` is a nonzerodivisor.
* `TauCeti.arithmeticHabiroRing.q_sub_one_pow_dvd_iff`: divisibility by powers of `q - 1` can be
  read off from the component of order `1`.
* `TauCeti.arithmeticHabiroRing.constantCoeff_taylorOne_surjective`: every element of `R` is the
  value at `q = 1` of an element of `H_R`.
* `TauCeti.arithmeticHabiroRing.quotientSpanQSubOneEquiv_quotientMap`,
  `TauCeti.arithmeticHabiroRing.completionQSubOneEquiv_mapₐ`: the two isomorphisms are natural in
  `R`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §1.1, paragraph 1.4, and
  §2.2, Theorem 2.9, where the quotients `H_R / (q ^ m - 1)` are identified with rings of `q`-Witt
  vectors. The proof here uses only the gluing equations.
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.3–1.4, Definition 1.1, for the ring `H_R`.
-/

public section

open Polynomial Ideal

namespace TauCeti

open DeltaRing TaylorProduct

namespace arithmeticHabiroRing

section FormallyEtale

variable (R : Type*) [CommRing R] [Algebra.FormallyEtale ℤ R]

/-- The element `q` of the arithmetic Habiro ring, the image of the variable of `ℤ[q]`. Its
component of order `m` is `ζ_m + x`. -/
noncomputable def q : arithmeticHabiroRing R :=
  ofCycloCompletion R (CycloCompletion.fromPoly ℤ _ X)

/-- The element `q` of `H_R` is the image of the variable of `ℤ[q]`. -/
@[simp]
theorem ofCycloCompletion_fromPoly_X :
    ofCycloCompletion R (CycloCompletion.fromPoly ℤ _ X) = q R := (rfl)

@[simp]
theorem coe_q_apply (m : ℕ+) : (q R : TaylorProduct R) m =
    PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) + PowerSeries.X := by
  rw [q, coe_ofCycloCompletion_apply, CycloCompletion.taylorAt_fromPoly]
  simp [add_comm]

@[simp]
theorem map_q {S : Type*} [CommRing S] [Algebra.FormallyEtale ℤ S] (g : R →+* S) :
    map g (q R) = q S :=
  map_ofCycloCompletion g _

/-- A change of coefficients maps the ideal `(q - 1)` into the ideal `(q - 1)`. -/
theorem span_q_sub_one_le_comap_map {S : Type*} [CommRing S] [Algebra.FormallyEtale ℤ S]
    (g : R →+* S) : span {q R - 1} ≤ (span {q S - 1}).comap (map g) := by
  rw [span_singleton_le_iff_mem, mem_comap, map_sub, map_q, map_one]
  exact mem_span_singleton_self _

/-- **The `q - 1` completion map** `c : H_R → R⟦X⟧`, with `X = q - 1`: the component of order `1`,
where the coefficients are read in `R` through the isomorphism `R[X]/(Φ_1) ≃ R`. For `R` étale over
`ℤ` it is the completion of `H_R` at `(q - 1)`, see `completionQSubOneEquiv`. -/
noncomputable def taylorOne : arithmeticHabiroRing R →+* PowerSeries R :=
  (PowerSeries.map (adjoinRootCyclotomicOneEquiv R PNat.one_coe : _ →+* R)).comp (taylor 1)

variable {R}

/-- The coefficients of `c(f)` are those of the component of order `1` of `f`. -/
theorem coeff_taylorOne (f : arithmeticHabiroRing R) (k : ℕ) :
    PowerSeries.coeff k (taylorOne R f) = adjoinRootCyclotomicOneEquiv R PNat.one_coe
      (PowerSeries.coeff k ((f : TaylorProduct R) 1)) := by
  rw [taylorOne, RingHom.comp_apply, PowerSeries.coeff_map, taylor_apply, RingHom.coe_coe]

/-- The value `f_1(0)` of `f` at `q = 1` is the constant coefficient of `c(f)`. -/
theorem constantCoeff_taylorOne (f : arithmeticHabiroRing R) :
    PowerSeries.constantCoeff (taylorOne R f) = adjoinRootCyclotomicOneEquiv R PNat.one_coe
      (PowerSeries.constantCoeff ((f : TaylorProduct R) 1)) := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorOne]

/-- The normalization `X = q - 1` of the completion map. -/
@[simp]
theorem taylorOne_q : taylorOne R (q R) = 1 + PowerSeries.X := by
  -- `simp` does not rewrite in the coefficient ring `R[X]/(Φ_m)` with `m = ((1 : ℕ+) : ℕ)`.
  rw [taylorOne, RingHom.comp_apply, taylor_apply, coe_q_apply, map_add, PowerSeries.map_C,
    PowerSeries.map_X, RingHom.coe_coe, adjoinRootCyclotomicOneEquiv_root, map_one]

/-- The completion map is natural in the étale `ℤ`-algebra. -/
@[simp]
theorem taylorOne_map {S : Type*} [CommRing S] [Algebra.FormallyEtale ℤ S] (g : R →+* S)
    (f : arithmeticHabiroRing R) :
    taylorOne S (map g f) = PowerSeries.map g (taylorOne R f) := by
  ext k
  rw [coeff_taylorOne, coe_map, TaylorProduct.map_apply, PowerSeries.coeff_map,
    adjoinRootCyclotomicOneEquiv_map, PowerSeries.coeff_map, coeff_taylorOne]

/-- The kernel of the completion map consists of the elements whose component of order `1` is
zero. -/
theorem taylorOne_eq_zero_iff_coe_apply_one_eq_zero {f : arithmeticHabiroRing R} :
    taylorOne R f = 0 ↔ (f : TaylorProduct R) 1 = 0 := by
  simp only [PowerSeries.ext_iff, coeff_taylorOne, map_zero, EmbeddingLike.map_eq_zero_iff]

/-- If a prime `ℓ` is invertible in the nonzero ring `R`, the completion map is not
injective. -/
theorem not_injective_taylorOne [Nontrivial R] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h : IsUnit (ℓ : R)) :
    ¬Function.Injective (taylorOne R) := by
  -- The map kills the idempotent which is `1` in the orders divisible by `ℓ` and `0` in the others.
  let e : TaylorProduct R := fun m ↦ if ℓ ∣ m then 1 else 0
  have he_apply (m : ℕ+) : e m = if ℓ ∣ m then 1 else 0 := rfl
  have he : e ∈ arithmeticHabiroRing R := by
    refine mem_arithmeticHabiroRing_iff_forall_prime_not_isUnit.2 fun p hp m n hn hu ↦ ?_
    -- An edge at `p ≠ ℓ` does not change whether `ℓ` divides the order.
    have hdvd : ℓ ∣ (n : ℕ) ↔ ℓ ∣ (m : ℕ) := by
      rw [hn, hℓ.out.dvd_mul, Nat.prime_dvd_prime_iff_eq hℓ.out hp.out, or_iff_right]
      rintro rfl
      exact hu h
    simp only [TaylorProduct.map_apply, he_apply, hdvd]
    split_ifs <;> simp
  intro hinj
  have h0 : (⟨e, he⟩ : arithmeticHabiroRing R) = 0 := hinj <| by
    rw [map_zero, taylorOne_eq_zero_iff_coe_apply_one_eq_zero]
    exact (he_apply 1).trans (ite_eq_right (by simpa using hℓ.out.ne_one))
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m : ℕ) = ℓ := ⟨⟨ℓ, hℓ.out.pos⟩, PNat.mk_coe _ _⟩
  have := (AdjoinRoot.nontrivial_iff_of_monic (cyclotomic.monic (m : ℕ) R)).2
    (degree_cyclotomic_pos _ R m.pos)
  have h1 : e = 0 := congrArg Subtype.val h0
  have h2 : (0 : TaylorProduct R) m = 1 := by rw [← h1, he_apply, ite_eq_left hm.symm.dvd]
  exact zero_ne_one h2

/-- If `R` is torsion-free, `q ^ n - 1` is a nonzerodivisor of the arithmetic Habiro ring for every
`n ≠ 0`. -/
theorem isRegular_q_pow_sub_one [Module.IsTorsionFree ℤ R] {n : ℕ} (hn : n ≠ 0) :
    IsRegular (q R ^ n - 1) := by
  refine isRegular_iff_mem_nonZeroDivisors.2 <| mem_nonZeroDivisors_of_injective
    (f := (arithmeticHabiroRing R).subtype) Subtype.val_injective ?_
  rw [← isRegular_iff_mem_nonZeroDivisors, Pi.isRegular_iff]
  intro m
  have hmn : (m * n : ℕ) ≠ 0 := mul_ne_zero m.ne_zero hn
  simpa using PowerSeries.isRegular_C_add_X_pow_sub_one
    (by rw [pow_mul, root_adjoinRoot_cyclotomic_pow_eq_one, one_pow])
    ((cyclotomic.monic (m : ℕ) R).isRegular_natCast_adjoinRoot hmn) (dvd_mul_left n _)

end FormallyEtale

section Descent

variable {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R]

/-- **Divisibility by `q - 1` is local.** Let `f` be a family over a torsion-free ring `R` with
`f_1(0) = 0`. If its image over the `p`-adic completion of `R` is divisible by `q - 1` in every
order for every prime `p`, then so is `f`. -/
private theorem q_sub_one_dvd_of_forall_prime {f : TaylorProduct R}
    (h1 : PowerSeries.constantCoeff (f 1) = 0)
    (h : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ+),
      PowerSeries.C (AdjoinRoot.root _) + PowerSeries.X - 1 ∣
        TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f m) (m : ℕ+) :
    PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) + PowerSeries.X - 1 ∣ f m := by
  obtain rfl | hm := eq_or_ne m 1
  · have h2 : AdjoinRoot.root (cyclotomic ((1 : ℕ+) : ℕ) R) = 1 :=
      root_adjoinRoot_cyclotomic_one R
    rw [h2, map_one, add_sub_cancel_left]
    exact PowerSeries.X_dvd_iff.2 h1
  -- `1 - ζ_m` divides the integer `m`, as `m ≠ 1`, so it is regular over torsion-free rings.
  have hm1 : (m : ℕ) ≠ 1 := by simpa using hm
  have hX (A : Type _) [CommRing A] :
      (PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) A)) + PowerSeries.X - 1 :
        PowerSeries _) =
      PowerSeries.X - PowerSeries.C (1 - AdjoinRoot.root (cyclotomic (m : ℕ) A)) := by
    rw [map_sub, map_one]
    ring
  let j (p : Nat.Primes) := AdjoinRoot.map
    (algebraMap R (AdicCompletion (span {((p : ℕ) : R)}) R)) _ _
      (map_cyclotomic (m : ℕ) _).symm.dvd
  have hj (p : Nat.Primes) : j p (1 - AdjoinRoot.root _) = 1 - AdjoinRoot.root _ := by simp [j]
  rw [hX]
  refine PowerSeries.X_sub_C_dvd_of_forall_X_sub_C_dvd_map j (fun p ↦ ?_) (fun b hb ↦ ?_) fun p ↦ ?_
  · have := AdicCompletion.isTorsionFree_int_span_natCast (M := R) (p : ℕ) (R := R)
    rw [hj]
    exact ((cyclotomic.monic _ _).isRegular_natCast_adjoinRoot m.ne_zero).left.of_dvd
      (one_sub_root_adjoinRoot_cyclotomic_dvd _ hm1)
  · -- If `m = (1 - ζ_m) d`, then `1 - ζ_m` divides `b` exactly when `m` divides `d b`.
    obtain ⟨d, hd⟩ := one_sub_root_adjoinRoot_cyclotomic_dvd R hm1
    have hd' : IsLeftRegular d := ((cyclotomic.monic (m : ℕ) R).isRegular_natCast_adjoinRoot
      m.ne_zero).left.of_dvd (Dvd.intro_left _ hd.symm)
    obtain ⟨c, hc⟩ := (AdjoinRoot.natCast_dvd_iff_forall_prime (a := d * b)
        (fun _ ↦ (map_cyclotomic (m : ℕ) _).symm) m.ne_zero).2 fun p ↦ by
      rw [← map_natCast (j p), hd, map_mul, mul_comm, map_mul]
      exact mul_dvd_mul_left _ (hb p)
    exact ⟨c, hd' (by dsimp only; rw [hc, hd]; ring)⟩
  · have := Fact.mk p.property
    have h3 := h p m
    rwa [hX, ← hj, TaylorProduct.map_apply] at h3

end Descent

section Etale

variable (R : Type*) [CommRing R] [Algebra.Etale ℤ R]

/-- **Every element of `R` is a value at `q = 1`.** For `R` étale over `ℤ`, the map `f ↦ f_1(0)`
from the arithmetic Habiro ring to `R` is surjective. -/
theorem constantCoeff_taylorOne_surjective :
    Function.Surjective fun f ↦ PowerSeries.constantCoeff (taylorOne R f) := by
  intro r
  -- At precision `2` only the constant coefficient in order `1` matters.
  obtain ⟨g, hg, h⟩ := (exists_mem_arithmeticHabiroRing_sub_mem_weightIdeal_iff (N := 2)
    (f := algebraMap R _ r)).2 fun p hp ↦ by
      have hφ := IsFrobeniusLift.completedEtaleFrobenius_bijective_of_etale_int p R
      let s : LocalHabiroRing (AdicCompletion (span {(p : R)}) R) p :=
        algebraMap (AdicCompletion (span {(p : R)}) R) _ (algebraMap R _ r)
      refine ⟨_, ((padicHabiroRing.toLocalEquiv p hφ).symm s).property,
        mem_weightIdeal_iff_coeff_eq_zero.2 fun m k hk ↦ ?_⟩
      obtain rfl : m = 1 := PNat.eq <| by
        have := le_weight m k
        have := m.pos
        rw [PNat.one_coe]
        omega
      have h1 := padicHabiroRing.toLocalEquiv_symm_apply hφ s ⟨1, by simpa using hp.out.ne_one⟩
      rw [map_algebraMap, Pi.sub_apply, h1]
      simp only [s, Pi.algebraMap_apply, sub_self, map_zero]
  refine ⟨⟨g, hg⟩, ?_⟩
  -- As in `taylorOne_q`, `simp` does not rewrite in the component of order `1`.
  have h2 := mem_weightIdeal_iff_coeff_eq_zero.1 h 1 0 (by simp)
  rw [Pi.sub_apply, map_sub, sub_eq_zero, Pi.algebraMap_apply, PowerSeries.algebraMap_apply,
    PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h2
  dsimp only
  rw [constantCoeff_taylorOne, h2, AlgEquiv.commutes, Algebra.algebraMap_self_apply]

variable {R}

/-- **Divisibility by `q - 1`.** For `R` étale over `ℤ`, the elements of the arithmetic Habiro ring
which vanish at `q = 1` are the multiples of `q - 1`. -/
theorem q_sub_one_dvd_iff {f : arithmeticHabiroRing R} :
    q R - 1 ∣ f ↔ PowerSeries.constantCoeff (taylorOne R f) = 0 := by
  refine ⟨fun ⟨g, hg⟩ ↦ by simp [hg], fun h ↦ ?_⟩
  have : Module.IsTorsionFree ℤ R := inferInstance
  have h1 : PowerSeries.constantCoeff ((f : TaylorProduct R) 1) = 0 := by
    rwa [constantCoeff_taylorOne, EmbeddingLike.map_eq_zero_iff] at h
  -- Over every completion `R̂_p`, the family `f` is `q - 1` times a glued family.
  have hloc (p : ℕ) [Fact p.Prime] := padicHabiroRing.exists_eq_eval_cyclotomic_mul (n := 1)
    (IsFrobeniusLift.completedEtaleFrobenius_bijective_of_etale_int p R)
    (mem_arithmeticHabiroRing_iff_map_mem_padicHabiroRing.1 f.property p) (by
      rw [TaylorProduct.map_apply, PowerSeries.constantCoeff_map, h1, map_zero])
  simp only [PNat.one_coe, cyclotomic_one, eval_sub, eval_X, eval_one,
    add_comm PowerSeries.X] at hloc
  choose g hg using q_sub_one_dvd_of_forall_prime h1 fun p _ m ↦
    let ⟨x, _, hx⟩ := hloc p
    ⟨x m, hx m⟩
  refine ⟨⟨g, mem_arithmeticHabiroRing_iff_map_mem_padicHabiroRing.2 fun p _ ↦ ?_⟩,
    Subtype.ext (funext fun m ↦ by simpa using hg m)⟩
  -- The quotients over `R` and over `R̂_p` agree, as `q - 1` is regular.
  obtain ⟨x, hx, hfx⟩ := hloc p
  convert hx using 1
  funext m
  have := AdicCompletion.isTorsionFree_int_span_natCast (M := R) p (R := R)
  have hreg := PowerSeries.isRegular_C_add_X_pow_sub_one (n := 1)
    (root_adjoinRoot_cyclotomic_pow_eq_one (AdicCompletion (span {(p : R)}) R) m)
    ((cyclotomic.monic _ _).isRegular_natCast_adjoinRoot m.ne_zero) (one_dvd _)
  rw [pow_one] at hreg
  refine hreg.left ?_
  dsimp only
  rw [← hfx, TaylorProduct.map_apply, TaylorProduct.map_apply, hg, map_mul]
  simp

/-- For `R` étale over `ℤ`, divisibility by a power of `q - 1` in the arithmetic Habiro ring can be
read off from the component of order `1`. -/
theorem q_sub_one_pow_dvd_iff {f : arithmeticHabiroRing R} {k : ℕ} :
    (q R - 1) ^ k ∣ f ↔ PowerSeries.X ^ k ∣ taylorOne R f := by
  refine ⟨fun h ↦ by simpa using map_dvd (taylorOne R) h, fun h ↦ ?_⟩
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    obtain ⟨g, rfl⟩ := q_sub_one_dvd_iff.2
      (PowerSeries.X_dvd_iff.1 ((dvd_pow_self _ k.succ_ne_zero).trans h))
    rw [pow_succ'] at h ⊢
    refine mul_dvd_mul_left _ (ih ?_)
    obtain ⟨c, hc⟩ := h
    exact ⟨c, PowerSeries.X_mul_cancel (by simpa [mul_assoc] using hc)⟩

/-- For `R` étale over `ℤ`, the kernel of the completion map consists of the elements which are
divisible by every power of `q - 1`. -/
theorem taylorOne_eq_zero_iff {f : arithmeticHabiroRing R} :
    taylorOne R f = 0 ↔ ∀ k, (q R - 1) ^ k ∣ f := by
  simp only [q_sub_one_pow_dvd_iff, PowerSeries.X_pow_dvd_iff]
  exact ⟨fun h k m _ ↦ by rw [h, map_zero],
    fun h ↦ PowerSeries.ext fun m ↦ (h (m + 1) m m.lt_succ_self).trans (map_zero _).symm⟩

variable (R)

/-- The kernel of `f ↦ f_1(0)` is the ideal generated by `q - 1`. -/
theorem ker_constantCoeff_comp_taylorOne :
    RingHom.ker (PowerSeries.constantCoeff.comp (taylorOne R)) = span {q R - 1} := by
  ext f
  rw [RingHom.mem_ker, RingHom.comp_apply, mem_span_singleton, q_sub_one_dvd_iff]

/-- **The quotient by `q - 1`.** For `R` étale over `ℤ`, the value at `q = 1` is an isomorphism
`H_R / (q - 1) ≃ R`. -/
noncomputable def quotientSpanQSubOneEquiv : (arithmeticHabiroRing R ⧸ span {q R - 1}) ≃+* R :=
  (Ideal.quotEquivOfEq (ker_constantCoeff_comp_taylorOne R).symm).trans <|
    RingHom.quotientKerEquivOfSurjective (constantCoeff_taylorOne_surjective R)

@[simp]
theorem quotientSpanQSubOneEquiv_mk (f : arithmeticHabiroRing R) :
    quotientSpanQSubOneEquiv R (Ideal.Quotient.mk _ f) = PowerSeries.constantCoeff (taylorOne R f) := by
  simp [quotientSpanQSubOneEquiv]

/-- The inverse of `H_R / (q - 1) ≃ R` sends the value of `f` at `q = 1` to the class of `f`. -/
@[simp]
theorem quotientSpanQSubOneEquiv_symm_constantCoeff_taylorOne (f : arithmeticHabiroRing R) :
    (quotientSpanQSubOneEquiv R).symm (PowerSeries.constantCoeff (taylorOne R f)) =
      Ideal.Quotient.mk _ f := by
  rw [← quotientSpanQSubOneEquiv_mk, RingEquiv.symm_apply_apply]

/-- The isomorphism `H_R / (q - 1) ≃ R` is natural in the étale `ℤ`-algebra. -/
@[simp]
theorem quotientSpanQSubOneEquiv_quotientMap {S : Type*} [CommRing S] [Algebra.Etale ℤ S] (g : R →+* S)
    (x : arithmeticHabiroRing R ⧸ span {q R - 1}) :
    quotientSpanQSubOneEquiv S (Ideal.quotientMap _ (map g) (span_q_sub_one_le_comap_map R g) x) =
      g (quotientSpanQSubOneEquiv R x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotientMap_mk, quotientSpanQSubOneEquiv_mk, quotientSpanQSubOneEquiv_mk, taylorOne_map,
    PowerSeries.constantCoeff_map]

/-- The ring homomorphism from the `(q - 1)`-adic completion of `H_R` to `R⟦X⟧` which extends the
completion map. -/
private noncomputable def completionQSubOneHom :
    AdicCompletion (span {q R - 1}) (arithmeticHabiroRing R) →+* PowerSeries R :=
  AdicCompletion.liftOfComplete (J := span {PowerSeries.X}) (taylorOne R) <| by
    simp [Ideal.map_span]

private theorem completionQSubOneHom_algebraMap (f : arithmeticHabiroRing R) :
    completionQSubOneHom R (algebraMap _ _ f) = taylorOne R f :=
  AdicCompletion.liftOfComplete_algebraMap _ _ f

private theorem completionQSubOneHom_bijective : Function.Bijective (completionQSubOneHom R) := by
  let a : AdicCompletion (span {q R - 1}) (arithmeticHabiroRing R) := algebraMap _ _ (q R - 1)
  have ha : completionQSubOneHom R a = PowerSeries.X := by
    rw [completionQSubOneHom_algebraMap, map_sub, taylorOne_q, map_one, add_sub_cancel_left]
  have hfg : (span {q R - 1}).FG := Submodule.fg_span_singleton _
  have : IsAdicComplete (span {a}) (AdicCompletion (span {q R - 1}) (arithmeticHabiroRing R)) := by
    have := AdicCompletion.isAdicComplete_self _ hfg
    rwa [Ideal.map_span, Set.image_singleton] at this
  have : IsHausdorff (span {completionQSubOneHom R a}) (PowerSeries R) := by
    rw [ha]
    infer_instance
  refine RingHom.bijective_of_bijective_mod_regular _ (a := a) ?_ (fun x hx ↦ ?_) fun y ↦ ?_
  · rw [ha]
    exact isRegular_iff_mem_nonZeroDivisors.2 MvPowerSeries.X_mem_nonZeroDivisors
  · -- Replace `x` by an element of `H_R` modulo `q - 1`.
    obtain ⟨f, hf⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg 1 x
    rw [pow_one, Ideal.map_span, Set.image_singleton, mem_span_singleton] at hf
    have h : completionQSubOneHom R a ∣ taylorOne R f := by
      rw [← completionQSubOneHom_algebraMap]
      simpa using dvd_sub hx (map_dvd (completionQSubOneHom R) hf)
    rw [ha, PowerSeries.X_dvd_iff, ← q_sub_one_dvd_iff] at h
    exact (dvd_sub_left (map_dvd (algebraMap _ _) h)).1 hf
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, hf⟩ := constantCoeff_taylorOne_surjective R (PowerSeries.constantCoeff y)
    refine ⟨algebraMap _ _ f, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, ha, completionQSubOneHom_algebraMap,
      mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero]
    exact hf

/-- **The `(q - 1)`-adic completion of the arithmetic Habiro ring.** For `R` étale over `ℤ`, the
component of order `1` induces an isomorphism from the `(q - 1)`-adic completion of `H_R` onto
`R⟦X⟧`, with `X = q - 1`. -/
noncomputable def completionQSubOneEquiv :
    AdicCompletion (span {q R - 1}) (arithmeticHabiroRing R) ≃+* PowerSeries R :=
  .ofBijective (completionQSubOneHom R) (completionQSubOneHom_bijective R)

/-- On `H_R` the isomorphism is the map `c`. -/
@[simp]
theorem completionQSubOneEquiv_algebraMap (f : arithmeticHabiroRing R) :
    completionQSubOneEquiv R (algebraMap _ _ f) = taylorOne R f :=
  completionQSubOneHom_algebraMap R f

/-- The completion map followed by the inverse of the isomorphism is the canonical map from `H_R` to
its completion. -/
@[simp]
theorem completionQSubOneEquiv_symm_taylorOne (f : arithmeticHabiroRing R) :
    (completionQSubOneEquiv R).symm (taylorOne R f) = algebraMap _ _ f := by
  rw [← completionQSubOneEquiv_algebraMap, RingEquiv.symm_apply_apply]

/-- The isomorphism of the `(q - 1)`-adic completion of `H_R` with `R⟦X⟧` is natural in the étale
`ℤ`-algebra. -/
@[simp]
theorem completionQSubOneEquiv_mapₐ {S : Type*} [CommRing S] [Algebra.Etale ℤ S] (g : R →+* S)
    (x : AdicCompletion (span {q R - 1}) (arithmeticHabiroRing R)) :
    completionQSubOneEquiv S
        (AdicCompletion.mapₐ (map g).toIntAlgHom (span_q_sub_one_le_comap_map R g) x) =
      PowerSeries.map g (completionQSubOneEquiv R x) := by
  -- `toIntAlgHom` does not change the underlying map.
  have h : span {q R - 1} ≤ (span {q S - 1}).comap (map g).toIntAlgHom :=
    span_q_sub_one_le_comap_map R g
  let u : AdicCompletion (span {q R - 1}) (arithmeticHabiroRing R) →+* PowerSeries S :=
    (completionQSubOneEquiv S : _ →+* _).comp (RingHomClass.toRingHom
      (AdicCompletion.mapₐ (map g).toIntAlgHom h))
  let v : AdicCompletion (span {q R - 1}) (arithmeticHabiroRing R) →+* PowerSeries S :=
    (PowerSeries.map g).comp (completionQSubOneEquiv R : _ →+* _)
  have hv (f : arithmeticHabiroRing R) : v (algebraMap _ _ f) = taylorOne S (map g f) := by
    rw [RingHom.comp_apply, RingHom.coe_coe, completionQSubOneEquiv_algebraMap, taylorOne_map]
  have hu (f : arithmeticHabiroRing R) : u (algebraMap _ _ f) = taylorOne S (map g f) := by
    have := RingHom.congr_fun (AdicCompletion.mapₐ_comp_algebraMap (map g).toIntAlgHom h) f
    rw [RingHom.comp_apply, RingHom.comp_apply] at this
    rw [RingHom.comp_apply, this, RingHom.coe_coe, completionQSubOneEquiv_algebraMap,
      RingHom.toIntAlgHom_toRingHom]
  -- Both sides are continuous, and they agree on `H_R`.
  have hle (w : AdicCompletion (span {q R - 1}) (arithmeticHabiroRing R) →+* PowerSeries S)
      (hw : ∀ f, w (algebraMap _ _ f) = taylorOne S (map g f)) :
      (span {q R - 1}).map (algebraMap _ _) ≤ (span {PowerSeries.X}).comap w := by
    rw [Ideal.map_span, Set.image_singleton, span_singleton_le_iff_mem, mem_comap, hw]
    simp
  exact RingHom.congr_fun (AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (hle u hu)
    (hle v hv) (RingHom.ext fun f ↦ (hu f).trans (hv f).symm)) x

end Etale

end arithmeticHabiroRing

end TauCeti
