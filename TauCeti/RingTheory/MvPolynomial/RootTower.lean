/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Perfection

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

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] {p : ℕ}

variable (R p) in
/-- The `n`-th level of the root tower of variable `i`, starting with the variable at level zero. -/
noncomputable def X (i : ι) (n : ℕ) : RootPolynomial R p ι :=
  Ideal.Quotient.mk _ (MvPolynomial.X (i, n))

@[simp]
theorem X_succ_pow (i : ι) (n : ℕ) : X R p i (n + 1) ^ p = X R p i n := by
  rw [X, X, ← map_pow, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨(i, n), rfl⟩

/-- The root variables at all levels generate the algebra. -/
theorem adjoin_range_X :
    Algebra.adjoin R (Set.range fun j : ι × ℕ ↦ X R p j.1 j.2) = ⊤ := by
  let f : MvPolynomial (ι × ℕ) R →ₐ[R] RootPolynomial R p ι := Ideal.Quotient.mkₐ R _
  have h := (AlgHom.range_eq_top f).mpr (Ideal.Quotient.mkₐ_surjective _ _)
  rw [← Algebra.map_top, ← MvPolynomial.adjoin_range_X, AlgHom.map_adjoin, ← Set.range_comp] at h
  exact h

/-- Evaluate a root polynomial by specifying a compatible root system for each variable. -/
noncomputable def aeval (x : ι → Perfection S p) : RootPolynomial R p ι →ₐ[R] S :=
  let f : MvPolynomial (ι × ℕ) R →ₐ[R] S :=
    MvPolynomial.aeval fun j ↦ coeffMonoidHom S p j.2 (x j.1)
  Ideal.Quotient.liftₐ _ f (by
    intro a ha
    refine RingHom.mem_ker.mp ((Ideal.span_le (I := RingHom.ker f.toRingHom)).mpr ?_ ha)
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, f])

@[simp]
theorem aeval_X (x : ι → Perfection S p) (i : ι) (n : ℕ) :
    aeval (R := R) x (X R p i n) = coeffMonoidHom S p n (x i) := by
  -- Evaluation on a quotient representative computes by polynomial evaluation.
  exact MvPolynomial.aeval_X (R := R) (fun j : ι × ℕ ↦ coeffMonoidHom S p j.2 (x j.1)) (i, n)

/-- Maps out of the root polynomial algebra are determined by every level of each tower. -/
@[ext]
theorem algHom_ext {f g : RootPolynomial R p ι →ₐ[R] S}
    (h : ∀ i n, f (X R p i n) = g (X R p i n)) : f = g :=
  Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun j ↦ h j.1 j.2)

end RootPolynomial

end TauCeti
