/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.RingTheory.Valuation.PValuation.Radical
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Data.Finsupp.Interval
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.RingTheory.MvPolynomial.Groebner.SeparatedBinomials

/-!
# Binomial presentations of finite extensions of the same p-rank

For a finite extension of the same p-rank of a henselian p-valued field, choose a cyclic
decomposition of the quotient of the value groups and lift its generators to radicals.
The powers of these radicals given by the cyclic orders belong to the base field.
The bounded monomials in the radicals run through the value cosets exactly once, so they
form a basis. Consequently the individual power equations present the extension.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, Corollary 3.9.
-/

public section

open MvPolynomial

namespace TauCeti.IsPValuation

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p d : ℕ}
  {V : ValuationSubring K} {W : ValuationSubring L}

private theorem exists_bounded_radical_monomial_basis [HenselianLocalRing V] [FiniteDimensional K L]
    (hV : IsPValuation p d V) (hW : IsPValuation p d W)
    (hVW : W.comap (algebraMap K L) = V) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (c : ι → K) (x : ι → L),
      (∀ i, 1 < n i) ∧ (∀ i, x i ^ n i = algebraMap K L (c i)) ∧
      (∏ i, n i) = Module.finrank K L ∧
      ∃ b : Module.Basis {a : ι →₀ ℕ // ∀ i, a i < n i} K L,
        ∀ a, b a = (a : ι →₀ ℕ).prod (fun i k ↦ x i ^ k) := by
  classical
  let T := radicalSubgroup K L
  let H := (Units.map (algebraMap K L : K →* L)).range.subgroupOf T
  have hcard : Nat.card (T ⧸ H) = Module.finrank K L :=
    hV.natCard_radicalQuotient_eq_finrank hW hVW
  let : Finite (T ⧸ H) := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact (Module.finrank_pos (R := K) (M := L)).ne')
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (T ⧸ H)
  let (i : ι) : NeZero (n i) := ⟨(zero_lt_one.trans (hn i)).ne'⟩
  let g := e.toMonoidHom.comp (QuotientGroup.mk' H)
  have hg : (g : T → _) = e ∘ QuotientGroup.mk' H := by
    simp only [g, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  obtain ⟨t, c, ht, hx⟩ := e.exists_radical_generator_lifts
  have htp (i : ι) (k : ℕ) :
      g (t i ^ k) = Pi.mulSingle i (Multiplicative.ofAdd (k : ZMod (n i))) := by
    simpa only [hg, Function.comp_apply, QuotientGroup.coe_mk'] using ht i k
  have hdegree : (∏ i, n i) = Module.finrank K L := by
    rw [← hcard, Nat.card_congr e.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)).symm
  let mon (a : {a : ι →₀ ℕ // ∀ i, a i < n i}) : T := ∏ i, t i ^ (a : ι →₀ ℕ) i
  have hmon (a : {a : ι →₀ ℕ // ∀ i, a i < n i}) (i : ι) :
      g (mon a) i = Multiplicative.ofAdd ((a : ι →₀ ℕ) i : ZMod (n i)) := by
    simp only [mon, map_prod, htp, Finset.univ_prod_mulSingle]
  let aEquiv := (Finsupp.boundedEquivPiFin n).trans
    (Equiv.piCongrRight fun i ↦ (ZMod.finEquiv (n i)).toEquiv.trans Multiplicative.ofAdd)
  have heq : g ∘ mon = aEquiv := by
    funext a i
    rw [Function.comp_apply, hmon]
    simp only [aEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply,
      Pi.map_apply, Finsupp.boundedEquivPiFin_apply]
    exact congrArg Multiplicative.ofAdd (ZMod.finEquiv_apply ⟨a.val i, a.property i⟩).symm
  have hquot : Function.Bijective ((QuotientGroup.mk' H) ∘ mon) := by
    apply (e.bijective.of_comp_iff' _).mp
    simpa only [← Function.comp_assoc, ← hg, heq] using aEquiv.bijective
  obtain ⟨b, hb⟩ := hV.exists_basis_radical_of_bijective hW hVW mon (by
    simpa only [Function.comp_def, QuotientGroup.coe_mk',
      ← hV.radicalQuotientMulEquiv_mk hW hVW] using
      (hV.radicalQuotientMulEquiv hW hVW).bijective.comp hquot)
  refine ⟨ι, inferInstance, n, c, (fun i ↦ (t i).val), hn, hx, hdegree, b, fun a ↦ ?_⟩
  rw [hb, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [mon]

/-- Every finite extension of a henselian p-valued field with the same p-rank has a
presentation by separate binomials `X i ^ n i - C (c i)`, where the product of the
exponents equals the extension degree. Evaluation at the chosen roots gives the
algebra isomorphism. -/
theorem exists_binomial_presentation [HenselianLocalRing V] [FiniteDimensional K L]
    (hV : IsPValuation p d V) (hW : IsPValuation p d W)
    (hVW : W.comap (algebraMap K L) = V) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (c : ι → K) (x : ι → L),
      (∀ i, 1 < n i) ∧ (∀ i, x i ^ n i = algebraMap K L (c i)) ∧
      (∏ i, n i) = Module.finrank K L ∧
      ∃ e : (MvPolynomial ι K ⧸ Ideal.span (Set.range (fun i ↦ X i ^ n i - C (c i)))) ≃ₐ[K] L,
        ∀ i, e (Ideal.Quotient.mk _ (X i)) = x i := by
  obtain ⟨ι, _, n, c, x, hn, hx, hdegree, b, hb⟩ := hV.exists_bounded_radical_monomial_basis hW hVW
  exact ⟨ι, inferInstance, n, c, x, hn, hx, hdegree,
    exists_algEquiv_quotient_span_range_X_pow_sub_C
      (fun i ↦ (zero_lt_one.trans (hn i)).ne') c x hx b hb⟩

end TauCeti.IsPValuation
