/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Pi
public import TauCeti.LinearAlgebra.Submodule.Pi.Coordinate
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
public import TauCeti.RingTheory.Grassmannian.Basic

/-!
# Finite direct sums of Grassmannian points

A finite family of quotients of ranks `k i` gives a quotient of the total module of rank
`∑ i, k i`. This extends the binary construction of `Module.Grassmannian.prod` to a varying
family, as needed to combine one period of a lattice chain into a single Grassmannian.

`Module.Grassmannian.mem_range_pi_iff` characterizes the image over any commutative ring.
The kernel must be stable under each coordinate idempotent, and the quotient on each axis
must have its prescribed rank. Stability alone would allow the entire quotient to come
from one summand. The construction commutes with arbitrary changes of test algebra.

## References

* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level
  structure*, §2.3.15.
* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric
  level structure, II*, Lemma 2.3.1.
-/

public section

universe w

open TensorProduct

variable {ι : Type*} {R : Type*} [CommRing R] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

namespace Module.Grassmannian

variable [Fintype ι] {k : ι → ℕ}

/-- The direct sum of a finite family of Grassmannian points, in quotient ranks. -/
noncomputable def pi (P : ∀ i, G(k i, M i; R)) : G(∑ i, k i, (∀ i, M i); R) where
  toSubmodule := Submodule.pi Set.univ fun i ↦ (P i).toSubmodule
  finite_quotient := by
    classical
    exact Module.Finite.equiv (Submodule.quotientPi fun i ↦ (P i).toSubmodule).symm
  projective_quotient := by
    classical
    exact Projective.of_equiv' (Submodule.quotientPi fun i ↦ (P i).toSubmodule).symm
  rankAtStalk_eq p := by
    classical
    rw [rankAtStalk_eq_of_equiv (Submodule.quotientPi fun i ↦ (P i).toSubmodule),
      rankAtStalk_pi, finsum_eq_sum_of_fintype]
    simp [rankAtStalk_eq]

@[simp]
theorem toSubmodule_pi (P : ∀ i, G(k i, M i; R)) :
    (pi P).toSubmodule = Submodule.pi Set.univ fun i ↦ (P i).toSubmodule := (rfl)

/-- The total kernel determines all the factors. -/
@[simp]
theorem pi_inj {P Q : ∀ i, G(k i, M i; R)} : pi P = pi Q ↔ P = Q := by
  classical
  refine ⟨fun h ↦ funext fun i ↦ Grassmannian.ext ?_, congrArg pi⟩
  simpa using congrArg (fun T : G(∑ i, k i, (∀ i, M i); R) ↦
    T.toSubmodule.comap (LinearMap.single R M i)) h

/-- **Image of the direct-sum map.** Coordinate stability splits the total quotient into
finite projective summands. Only their ranks need to be tested separately. -/
theorem mem_range_pi_iff [DecidableEq ι] (T : G(∑ i, k i, (∀ i, M i); R)) :
    T ∈ Set.range (pi (k := k)) ↔
      (∀ x ∈ T.toSubmodule, ∀ i, Pi.single i (x i) ∈ T.toSubmodule) ∧
      ∀ i p, rankAtStalk (R := R)
        (M i ⧸ T.toSubmodule.comap (LinearMap.single R M i)) p = k i := by
  rw [← Submodule.pi_comap_single_eq_iff]
  constructor
  · rintro ⟨P, rfl⟩
    constructor
    · simp
    · intro i p
      rw [toSubmodule_pi, Submodule.comap_single_pi_univ, rankAtStalk_eq]
  · rintro ⟨hs, hr⟩
    let K := fun i ↦ T.toSubmodule.comap (LinearMap.single R M i)
    let Q := fun i ↦ M i ⧸ K i
    let e : ((∀ i, M i) ⧸ T.toSubmodule) ≃ₗ[R] (∀ i, Q i) :=
      (Submodule.quotEquivOfEq _ _ hs.symm).trans (Submodule.quotientPi K)
    have : Module.Finite R (∀ i, Q i) := Module.Finite.equiv e
    have : Projective R (∀ i, Q i) := Projective.of_equiv' e
    have hp (i : ι) : Projective R (Q i) :=
      Projective.of_split (LinearMap.single R Q i) (LinearMap.proj i)
        (LinearMap.proj_comp_single_same ..)
    refine ⟨fun i ↦ ⟨K i, Module.Finite.of_pi Q i, hp i, hr i⟩, Grassmannian.ext ?_⟩
    rw [toSubmodule_pi]
    exact hs

variable [DecidableEq ι] {A B : Type w} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Direct sum on test-algebra points, transported along tensor distributivity. -/
noncomputable def piBaseChange (P : ∀ i, G(k i, A ⊗[R] M i; A)) :
    G(∑ i, k i, A ⊗[R] (∀ i, M i); A) :=
  (piRight R A A M).symm.grassmannianCongr (pi P)

/-- Under tensor distributivity the total kernel is the product of the kernels. -/
theorem toSubmodule_piBaseChange (P : ∀ i, G(k i, A ⊗[R] M i; A)) :
    (piBaseChange P).toSubmodule =
      (Submodule.pi Set.univ fun i ↦ (P i).toSubmodule).comap (piRight R A A M).toLinearMap := by
  rw [piBaseChange, LinearEquiv.toSubmodule_grassmannianCongr_apply, toSubmodule_pi,
    Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]

/-- Membership in the total kernel can be tested after each coordinate projection. -/
@[simp]
theorem mem_piBaseChange_iff {P : ∀ i, G(k i, A ⊗[R] M i; A)}
    {x : A ⊗[R] (∀ i, M i)} :
    x ∈ (piBaseChange P).toSubmodule ↔
      ∀ i, (LinearMap.proj i).lTensor A x ∈ (P i).toSubmodule := by
  simp [toSubmodule_piBaseChange, Submodule.mem_pi, piRight_apply,
    piRightHom_apply_eq_lTensor_proj]

@[simp]
theorem piBaseChange_inj {P Q : ∀ i, G(k i, A ⊗[R] M i; A)} :
    piBaseChange P = piBaseChange Q ↔ P = Q := by
  rw [piBaseChange, piBaseChange, Equiv.apply_eq_iff_eq, pi_inj]

/-- To test the image over an algebra, unpack the total point by tensor distributivity
and apply the coordinate and rank tests of `mem_range_pi_iff`. -/
theorem mem_range_piBaseChange_iff (T : G(∑ i, k i, A ⊗[R] (∀ i, M i); A)) :
    T ∈ Set.range (piBaseChange (k := k)) ↔
      (piRight R A A M).grassmannianCongr T ∈ Set.range (pi (k := k)) := by
  simp only [Set.mem_range, piBaseChange, ← LinearEquiv.grassmannianCongr_symm,
    Equiv.symm_apply_eq]

/-- The direct sum of points commutes with arbitrary extension of the test algebra. -/
@[simp]
theorem map_piBaseChange (f : A →ₐ[R] B) (P : ∀ i, G(k i, A ⊗[R] M i; A)) :
    map f (piBaseChange P) = piBaseChange (fun i ↦ map f (P i)) := by
  refine eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_piBaseChange_iff] at hx ⊢
  intro i
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  exact rTensor_mem_map f (hx i)

end Module.Grassmannian
