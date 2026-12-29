/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Etale.HabiroRing.Approximation
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.LocalDetection
import TauCeti.RingTheory.PowerSeries.Adic.CompletionMap
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The arithmetic Habiro ring at `q = 1`

Let `R` be formally étale over `ℤ`. The arithmetic Habiro ring `H_R` contains the element `q`
(`TauCeti.arithmeticHabiroRing.q`) whose component of order `m` is `ζ_m + x`. In order `1` the
algebra `R[X]/(Φ_1)` is `R`, so the component of order `1` of an element of `H_R` is a power series
over `R` in `X = q - 1`. This gives a ring homomorphism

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

* `TauCeti.arithmeticHabiroRing.taylorOne R`: the map `c : H_R →+* R⟦X⟧`.
* `TauCeti.arithmeticHabiroRing.quotientSpanQSubOneEquiv R`: the isomorphism `H_R / (q - 1) ≃+* R`.
* `TauCeti.arithmeticHabiroRing.completionQSubOneEquiv R`: the isomorphism from the `(q - 1)`-adic
  completion of `H_R` onto `R⟦X⟧`.

## Main results

* `TauCeti.arithmeticHabiroRing.taylorOne_q`, `TauCeti.arithmeticHabiroRing.taylorOne_map`: the
  value at `q`, and naturality in `R`.
* `TauCeti.arithmeticHabiroRing.taylorOne_ofCycloCompletion`: on the image of the classical Habiro
  ring, `c` is the Taylor expansion at `q = 1`.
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

/-- On the image of the classical Habiro ring the completion map is the Taylor expansion at
`q = 1`. -/
@[simp]
theorem taylorOne_ofCycloCompletion (x : CycloCompletion ℤ {n | 0 < n}) :
    taylorOne R (ofCycloCompletion R ℤ x) =
      CycloCompletion.taylorAt (S := {n | 0 < n}) Nat.one_pos (1 : R) (by simp) x := by
  -- As a map of `ℤ`-algebras, the isomorphism has the same underlying function by definition.
  let e : AdjoinRoot (cyclotomic ((1 : ℕ+) : ℕ) R) →ₐ[ℤ] R :=
    (adjoinRootCyclotomicOneEquiv R PNat.one_coe).toAlgHom.restrictScalars ℤ
  have he : e (AdjoinRoot.root (cyclotomic ((1 : ℕ+) : ℕ) R)) = 1 :=
    adjoinRootCyclotomicOneEquiv_root (R := R) PNat.one_coe
  have h := CycloCompletion.taylorAt_algHom_apply (S := {n | 0 < n}) (1 : ℕ+).pos
    (aeval_root_cyclotomic ℤ R ((1 : ℕ+) : ℕ)) e x
  simp only [he] at h
  rw [taylorOne, RingHom.comp_apply, taylor_apply, coe_ofCycloCompletion_apply]
  exact h.symm

/-- The normalization `X = q - 1` of the completion map. -/
@[simp]
theorem taylorOne_q : taylorOne R (q R) = 1 + PowerSeries.X := by
  rw [← ofCycloCompletion_fromPoly_X, taylorOne_ofCycloCompletion,
    CycloCompletion.taylorAt_fromPoly]
  simp [add_comm]

variable (R) in
private theorem taylorOne_q_sub_one : taylorOne R (q R - 1) = PowerSeries.X := by
  rw [map_sub, taylorOne_q, map_one, add_sub_cancel_left]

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
  rw [← isRegular_iff_mem_nonZeroDivisors]
  convert TaylorProduct.isRegular_pi_X_add_C_root_pow_sub_one (fun _ ↦ R) hn using 1
  funext m
  simp

end FormallyEtale

section Etale

variable (R : Type*) [CommRing R] [Algebra.Etale ℤ R]

/-- **Every element of `R` is a value at `q = 1`.** For `R` étale over `ℤ`, the map `f ↦ f_1(0)`
from the arithmetic Habiro ring to `R` is surjective. -/
theorem constantCoeff_taylorOne_surjective :
    Function.Surjective (PowerSeries.constantCoeff.comp (taylorOne R)) := by
  intro r
  -- At precision `2` only the constant coefficient in order `1` matters.
  obtain ⟨g, hg, h⟩ := (exists_mem_arithmeticHabiroRing_sub_mem_weightIdeal_iff (N := 2)
    (f := algebraMap R _ r)).2 fun p hp ↦ by
      have hφ := IsFrobeniusLift.completedEtaleFrobenius_bijective_of_etale_int p R
      let s : LocalHabiroRing (AdicCompletion (span {(p : R)}) R) p :=
        algebraMap (AdicCompletion (span {(p : R)}) R) _ (algebraMap R _ r)
      refine ⟨_, ((padicHabiroRing.toLocalEquiv p hφ).symm s).property,
        PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.2 fun m k hk ↦ ?_⟩
      obtain rfl : m = 1 := PNat.eq <| by
        have := le_weight m k
        have := m.pos
        rw [PNat.one_coe]
        omega
      have h1 := padicHabiroRing.toLocalEquiv_symm_apply hφ s ⟨1, by simpa using hp.out.ne_one⟩
      rw [map_algebraMap, Pi.sub_apply, h1]
      simp only [s, Pi.algebraMap_apply, sub_self, map_zero]
  refine ⟨⟨g, hg⟩, ?_⟩
  -- `simp` changes the index `((1 : ℕ+) : ℕ)` of the ring `R[X]/(Φ_1)`, and then gets stuck.
  have h2 := PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1 h 1 0 (by simp)
  rw [Pi.sub_apply, map_sub, sub_eq_zero, Pi.algebraMap_apply, PowerSeries.algebraMap_apply,
    PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h2
  rw [RingHom.comp_apply, constantCoeff_taylorOne, h2, AlgEquiv.commutes,
    Algebra.algebraMap_self_apply]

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
  simp only [PNat.one_coe, cyclotomic_one, eval_sub, eval_X, eval_one] at hloc
  have hdvd (m : ℕ+) : PowerSeries.X + PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) - 1 ∣
      (f : TaylorProduct R) m := by
    refine CycloCompletion.X_add_C_root_sub_one_dvd_of_forall_adicCompletion
      (fun hm ↦ ?_) fun p ↦ ?_
    · obtain rfl : m = 1 := PNat.eq hm
      exact h1
    · have : Fact (p : ℕ).Prime := ⟨p.property⟩
      obtain ⟨x, _, hx⟩ := hloc p
      exact ⟨x m, by rw [← hx, TaylorProduct.map_apply]⟩
  choose g hg using hdvd
  refine ⟨⟨g, mem_arithmeticHabiroRing_iff_map_mem_padicHabiroRing.2 fun p _ ↦ ?_⟩,
    Subtype.ext (funext fun m ↦ by simpa using hg m)⟩
  -- The quotients over `R` and over `R̂_p` agree, as `q - 1` is regular.
  obtain ⟨x, hx, hfx⟩ := hloc p
  convert hx using 1
  funext m
  have := AdicCompletion.isTorsionFree_int_span_natCast (M := R) p (R := R)
  have hreg := TaylorProduct.isRegular_X_add_C_pow_sub_one_of_pow_eq_one m.ne_zero
    (root_adjoinRoot_cyclotomic_pow_eq_one (AdicCompletion (span {(p : R)}) R) m) one_ne_zero
  rw [pow_one] at hreg
  refine hreg.left ?_
  dsimp only
  rw [← hfx, TaylorProduct.map_apply, TaylorProduct.map_apply, hg, map_mul]
  simp

/-- For `R` étale over `ℤ`, divisibility by a power of `q - 1` in the arithmetic Habiro ring can be
read off from the component of order `1`. -/
theorem q_sub_one_pow_dvd_iff {f : arithmeticHabiroRing R} {k : ℕ} :
    (q R - 1) ^ k ∣ f ↔ PowerSeries.X ^ k ∣ taylorOne R f :=
  (PowerSeries.X_pow_dvd_apply_iff_pow_dvd (taylorOne_q_sub_one R) fun _ ↦ q_sub_one_dvd_iff.2).symm

/-- For `R` étale over `ℤ`, the kernel of the completion map consists of the elements which are
divisible by every power of `q - 1`. -/
theorem taylorOne_eq_zero_iff {f : arithmeticHabiroRing R} :
    taylorOne R f = 0 ↔ ∀ k, (q R - 1) ^ k ∣ f :=
  PowerSeries.apply_eq_zero_iff_forall_pow_dvd (taylorOne_q_sub_one R) fun _ ↦ q_sub_one_dvd_iff.2

variable (R)

/-- The kernel of `f ↦ f_1(0)` is the ideal generated by `q - 1`. -/
theorem ker_constantCoeff_comp_taylorOne :
    RingHom.ker (PowerSeries.constantCoeff.comp (taylorOne R)) = span {q R - 1} :=
  PowerSeries.ker_constantCoeff_comp_eq_span (taylorOne_q_sub_one R) fun _ ↦ q_sub_one_dvd_iff.2

/-! The general criterion for completions is stated for homomorphisms of algebras. It is applied to
`taylorOne R` as a homomorphism of `ℤ`-algebras, and the next three lemmas are its hypotheses. -/

private theorem toIntAlgHom_taylorOne_q_sub_one :
    (taylorOne R).toIntAlgHom' (q R - 1) = PowerSeries.X := by
  rw [RingHom.toIntAlgHom'_apply, taylorOne_q_sub_one]

variable {R} in
private theorem q_sub_one_dvd_of_toIntAlgHom_taylorOne (f : arithmeticHabiroRing R)
    (hf : PowerSeries.constantCoeff ((taylorOne R).toIntAlgHom' f) = 0) : q R - 1 ∣ f :=
  q_sub_one_dvd_iff.2 (by rwa [RingHom.toIntAlgHom'_apply] at hf)

private theorem constantCoeff_toIntAlgHom_taylorOne_surjective :
    Function.Surjective (PowerSeries.constantCoeff.comp
      ((taylorOne R).toIntAlgHom' : arithmeticHabiroRing R →+* PowerSeries R)) := by
  rw [RingHom.toIntAlgHom'_toRingHom]
  exact constantCoeff_taylorOne_surjective R

/-- **The quotient by `q - 1`.** For `R` étale over `ℤ`, the value at `q = 1` is an isomorphism
`H_R / (q - 1) ≃ R`. -/
noncomputable def quotientSpanQSubOneEquiv : (arithmeticHabiroRing R ⧸ span {q R - 1}) ≃+* R :=
  (PowerSeries.quotientSpanEquivOfMapEqX (toIntAlgHom_taylorOne_q_sub_one R)
    q_sub_one_dvd_of_toIntAlgHom_taylorOne
    (constantCoeff_toIntAlgHom_taylorOne_surjective R)).toRingEquiv

/-- The isomorphism is that of the general criterion, by definition. -/
private theorem quotientSpanQSubOneEquiv_apply (x : arithmeticHabiroRing R ⧸ span {q R - 1}) :
    quotientSpanQSubOneEquiv R x =
      PowerSeries.quotientSpanEquivOfMapEqX (toIntAlgHom_taylorOne_q_sub_one R)
        q_sub_one_dvd_of_toIntAlgHom_taylorOne
        (constantCoeff_toIntAlgHom_taylorOne_surjective R) x :=
  rfl

@[simp]
theorem quotientSpanQSubOneEquiv_mk (f : arithmeticHabiroRing R) :
    quotientSpanQSubOneEquiv R (Ideal.Quotient.mk _ f) =
      PowerSeries.constantCoeff (taylorOne R f) := by
  rw [quotientSpanQSubOneEquiv_apply, PowerSeries.quotientSpanEquivOfMapEqX_mk,
    RingHom.toIntAlgHom'_apply]

/-- The inverse of `H_R / (q - 1) ≃ R` sends the value of `f` at `q = 1` to the class of `f`. -/
@[simp]
theorem quotientSpanQSubOneEquiv_symm_constantCoeff_taylorOne (f : arithmeticHabiroRing R) :
    (quotientSpanQSubOneEquiv R).symm (PowerSeries.constantCoeff (taylorOne R f)) =
      Ideal.Quotient.mk _ f := by
  rw [← quotientSpanQSubOneEquiv_mk, RingEquiv.symm_apply_apply]

/-- The isomorphism `H_R / (q - 1) ≃ R` is natural in the étale `ℤ`-algebra. -/
@[simp]
theorem quotientSpanQSubOneEquiv_quotientMap {S : Type*} [CommRing S] [Algebra.Etale ℤ S]
    (g : R →+* S) (x : arithmeticHabiroRing R ⧸ span {q R - 1}) :
    quotientSpanQSubOneEquiv S (Ideal.quotientMap _ (map g) (span_q_sub_one_le_comap_map R g) x) =
      g (quotientSpanQSubOneEquiv R x) := by
  rw [quotientSpanQSubOneEquiv_apply, quotientSpanQSubOneEquiv_apply]
  exact PowerSeries.quotientSpanEquivOfMapEqX_quotientMap _ _ _ _ _ _ (map g) g
    (fun f ↦ by rw [RingHom.toIntAlgHom'_apply, RingHom.toIntAlgHom'_apply, taylorOne_map]) _ x

/-- **The `(q - 1)`-adic completion of the arithmetic Habiro ring.** For `R` étale over `ℤ`, the
component of order `1` induces an isomorphism from the `(q - 1)`-adic completion of `H_R` onto
`R⟦X⟧`, with `X = q - 1`. -/
noncomputable def completionQSubOneEquiv :
    AdicCompletion (span {q R - 1}) (arithmeticHabiroRing R) ≃+* PowerSeries R :=
  (PowerSeries.completionEquivOfMapEqX (toIntAlgHom_taylorOne_q_sub_one R)
    q_sub_one_dvd_of_toIntAlgHom_taylorOne
    (constantCoeff_toIntAlgHom_taylorOne_surjective R)).toRingEquiv

/-- The isomorphism is that of the general criterion, by definition. -/
private theorem completionQSubOneEquiv_apply
    (x : AdicCompletion (span {q R - 1}) (arithmeticHabiroRing R)) :
    completionQSubOneEquiv R x =
      PowerSeries.completionEquivOfMapEqX (toIntAlgHom_taylorOne_q_sub_one R)
        q_sub_one_dvd_of_toIntAlgHom_taylorOne
        (constantCoeff_toIntAlgHom_taylorOne_surjective R) x :=
  rfl

/-- On `H_R` the isomorphism is the map `c`. -/
@[simp]
theorem completionQSubOneEquiv_algebraMap (f : arithmeticHabiroRing R) :
    completionQSubOneEquiv R (algebraMap _ _ f) = taylorOne R f := by
  rw [completionQSubOneEquiv_apply, PowerSeries.completionEquivOfMapEqX_algebraMap,
    RingHom.toIntAlgHom'_apply]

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
  rw [completionQSubOneEquiv_apply, completionQSubOneEquiv_apply]
  exact PowerSeries.completionEquivOfMapEqX_mapₐ _ _ _ _ _ _ (map g).toIntAlgHom g
    (fun f ↦ by rw [RingHom.toIntAlgHom'_apply, RingHom.toIntAlgHom'_apply,
      RingHom.toIntAlgHom_apply, taylorOne_map]) _ x

end Etale

end arithmeticHabiroRing

end TauCeti
