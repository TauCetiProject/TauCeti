/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Perfection
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Quotient.Lift

/-!
# Polynomial algebras with compatible roots of the variables

The algebra `R[Xᵢ^(1/p^∞)]` represents families of compatible root systems in an
`R`-algebra. Only the variables acquire roots, so the construction works over a
mixed-characteristic base. Its adic completion is the source of the presentations
of large algebras in Bhatt and Scholze, *Prisms and prismatic cohomology*, Definition 15.1.
-/

public section

namespace TauCeti

open Ideal Perfection

/-- The polynomial algebra with a compatible tower of `p`-power roots for each variable.
The index `(i, n)` stands for the `p^n`-th root of the variable indexed by `i`. -/
abbrev RootPolynomial (R : Type*) [CommRing R] (p : ℕ) (ι : Type*) :=
  MvPolynomial (ι × ℕ) R ⧸ Ideal.span (Set.range fun j : ι × ℕ ↦
    MvPolynomial.X (j.1, j.2 + 1) ^ p - MvPolynomial.X j : Set (MvPolynomial (ι × ℕ) R))

namespace RootPolynomial

variable {R S ι : Type*} [CommRing R] {p : ℕ}

variable (R p) in
/-- The `n`-th level of the root tower of variable `i`, starting with the variable at level zero. -/
noncomputable def X (i : ι) (n : ℕ) : RootPolynomial R p ι :=
  Ideal.Quotient.mk _ (MvPolynomial.X (i, n))

@[simp]
theorem mk_X (i : ι) (n : ℕ) :
    Ideal.Quotient.mk _ (MvPolynomial.X (i, n)) = X R p i n :=
  (rfl)

@[simp]
theorem X_succ_pow (i : ι) (n : ℕ) : X R p i (n + 1) ^ p = X R p i n := by
  rw [X, X, ← map_pow, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨(i, n), rfl⟩

/-- The root variables at all levels generate the algebra. -/
@[simp]
theorem adjoin_range_X :
    Algebra.adjoin R (Set.range fun j : ι × ℕ ↦ X R p j.1 j.2) = ⊤ :=
  Ideal.adjoin_range_quotient_mk_X_eq_top _

section

variable [CommRing S] [Algebra R S]

/-- Evaluate a root polynomial by specifying a compatible root system for each variable. -/
noncomputable def aeval (x : ι → Perfection S p) : RootPolynomial R p ι →ₐ[R] S :=
  MvPolynomial.quotientLift (fun j : ι × ℕ ↦ coeffMonoidHom S p j.2 (x j.1)) (by
    intro j
    simp)

@[simp]
theorem aeval_X (x : ι → Perfection S p) (i : ι) (n : ℕ) :
    aeval (R := R) x (X R p i n) = coeffMonoidHom S p n (x i) := by
  rw [aeval, ← mk_X, MvPolynomial.quotientLift_mk, MvPolynomial.aeval_X]

end

/-- Maps out of the root polynomial algebra are determined by every level of each tower. -/
@[ext]
theorem algHom_ext [Semiring S] [Algebra R S] {f g : RootPolynomial R p ι →ₐ[R] S}
    (h : ∀ i n, f (X R p i n) = g (X R p i n)) : f = g :=
  AlgHom.ext_of_adjoin_eq_top adjoin_range_X <| by
    rintro _ ⟨⟨i, n⟩, rfl⟩
    exact h i n

end RootPolynomial

end TauCeti
