/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.RingTheory.Valuation.PValuation.Radical
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Data.Finsupp.Interval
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

-- Lift the generators of the cyclic factors to radicals and descend their defining powers.
private theorem exists_radical_generator_lifts {ι : Type*} [DecidableEq ι] {n : ι → ℕ}
    (e : (radicalSubgroup K L ⧸
        (Units.map (algebraMap K L : K →* L)).range.subgroupOf (radicalSubgroup K L)) ≃*
      ((i : ι) → Multiplicative (ZMod (n i)))) :
    ∃ (t : ι → radicalSubgroup K L) (c : ι → K),
      (∀ (i : ι) (k : ℕ), e (QuotientGroup.mk (t i ^ k)) =
        Pi.mulSingle i (Multiplicative.ofAdd (k : ZMod (n i)))) ∧
      (∀ i, ((t i).val : L) ^ n i = algebraMap K L (c i)) := by
  let T := radicalSubgroup K L
  let H := (Units.map (algebraMap K L : K →* L)).range.subgroupOf T
  let g := e.toMonoidHom.comp (QuotientGroup.mk' H)
  have hg : Function.Surjective g := e.surjective.comp QuotientGroup.mk_surjective
  choose t ht using fun i ↦ hg (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))
  have htp (i : ι) (k : ℕ) :
      g (t i ^ k) = Pi.mulSingle i (Multiplicative.ofAdd (k : ZMod (n i))) := by
    rw [map_pow, ht, ← Pi.mulSingle_pow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow, nsmul_eq_mul]
  have hbase (i : ι) : t i ^ n i ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    apply e.injective
    rw [map_one]
    simpa [g, ZMod.natCast_self, QuotientGroup.mk'_apply] using htp i (n i)
  choose u hu using fun i ↦ (Subgroup.mem_subgroupOf.mp (hbase i) :
    ((t i ^ n i : T) : Lˣ) ∈ (Units.map (algebraMap K L : K →* L)).range)
  let x (i : ι) : L := (t i).val
  have hx (i : ι) : x i ^ n i = algebraMap K L (u i : K) := by
    simpa [x] using (congrArg Units.val (hu i)).symm
  exact ⟨t, fun i ↦ (u i : K), htp, hx⟩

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
  obtain ⟨t, c, ht, hx⟩ := exists_radical_generator_lifts e
  have htp (i : ι) (k : ℕ) :
      g (t i ^ k) = Pi.mulSingle i (Multiplicative.ofAdd (k : ZMod (n i))) := ht i k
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
    rw [← Fin.natCast_eq_mk (a.property i)]
    let : CommRing (Fin (n i)) := Fin.instCommRing _
    exact congrArg Multiplicative.ofAdd (map_natCast (ZMod.finEquiv (n i)) _).symm
  have hquot : Function.Bijective ((QuotientGroup.mk' H) ∘ mon) :=
    (e.bijective.of_comp_iff' _).mp (heq.symm ▸ aEquiv.bijective)
  obtain ⟨b, hb⟩ := hV.exists_basis_radical_of_bijective hW hVW mon (by
    convert (hV.radicalQuotientMulEquiv hW hVW).bijective.comp hquot using 1
    funext a
    exact (hV.radicalQuotientMulEquiv_mk hW hVW (mon a)).symm)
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
