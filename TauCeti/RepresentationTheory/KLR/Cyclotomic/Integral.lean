/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
public import TauCeti.RepresentationTheory.KLR.Integral
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Integrality of dots in cyclotomic quiver Hecke algebras

In the cyclotomic quotient `R^Λₙ` the first dot satisfies `y₁ ^ Λ(i₁) e(i) = 0` on every
sequence idempotent, so it is integral, and hence so is every dot. This holds over every
commutative ring and for every choice of parameters, including parameters which are not
homogeneous. Then the dots generate a subalgebra of `R^Λₙ` that is finitely generated as a
module over the coefficient ring. This is the input that bounds dot exponents in the
finiteness theorem for cyclotomic quotients.

The dot on strand `r` satisfies one monic polynomial in every cyclotomic quotient `R^Λₙ` with
`r < n`, by the uniform dot propagation in `TauCeti.RepresentationTheory.KLR.Integral`.
This uniformity over the number of strands is what vanishing along a colour needs.

## Main results

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_monic_forall_aeval_mkAlgHom_y_eq_zero`: the
  dot on a given strand satisfies one monic polynomial in all cyclotomic quotients.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.isIntegral_mkAlgHom_y`: every dot of a cyclotomic
  quiver Hecke algebra is integral over the coefficient ring.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.finite_adjoin_range_mkAlgHom_y`: the dots of a
  cyclotomic quiver Hecke algebra generate a module-finite subalgebra.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Lemma 4.3 and Corollary 4.4, for graded parameters; the
  induction along the strands here follows their argument, which only uses that each `Q` is
  monic in its second variable up to a unit.
-/

public section

noncomputable section

namespace TauCeti.KLR

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra Polynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {Λ : I → ℕ}

variable (P Λ) in
/-- **Uniform dot relations in cyclotomic quotients.** For each strand position `r` there is one
monic polynomial annihilating the dot `yᵣ` in every cyclotomic quotient `R^Λₙ` with `r < n`,
whatever the number of strands `n`. This holds for all parameters, over every commutative
ring. -/
theorem exists_monic_forall_aeval_mkAlgHom_y_eq_zero (r : ℕ) :
    ∃ p : k[X], p.Monic ∧ ∀ (n : ℕ) (hr : r < n),
      aeval (mkAlgHom (Λ := Λ) (y (P := P) (n := n) ⟨r, hr⟩)) p = 0 := by
  induction r with
  | zero => exact ⟨X ^ ∑ c, Λ c, monic_X_pow _, fun n hr => by
      rw [map_pow, aeval_X, mkAlgHom_y_pow_sum_eq_zero _ rfl]⟩
  | succ r ih =>
    obtain ⟨p, hp, hpy⟩ := ih
    obtain ⟨q, hq, H⟩ := exists_monic_forall_aeval_map_y_succ_eq_zero P hp
    exact ⟨q, hq, fun n hr => H mkAlgHom ⟨r, by omega⟩ (hpy n (by omega))⟩

/-- Every dot of a cyclotomic quiver Hecke algebra is integral over the coefficient ring. This
holds for all parameters, over every commutative ring. -/
theorem isIntegral_mkAlgHom_y (r : Fin n) : IsIntegral k (mkAlgHom (Λ := Λ) (y (P := P) r)) := by
  obtain ⟨p, hp, hpy⟩ := exists_monic_forall_aeval_mkAlgHom_y_eq_zero P Λ r
  exact ⟨p, hp, by rw [← aeval_def]; exact hpy n r.isLt⟩

/-- The dots of a cyclotomic quiver Hecke algebra generate a subalgebra which is a finitely
generated module over the coefficient ring. -/
theorem finite_adjoin_range_mkAlgHom_y :
    Module.Finite k (Algebra.adjoin k (Set.range (mkAlgHom (Λ := Λ) ∘ y (P := P) (n := n)))) := by
  refine .of_fg ((Set.finite_range _).fg_adjoin_of_pairwise_commute ?_ ?_)
  · rintro _ ⟨r, rfl⟩ _ ⟨t, rfl⟩ -
    exact (commute_y r t).map mkAlgHom
  · rintro _ ⟨r, rfl⟩
    exact isIntegral_mkAlgHom_y r

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
