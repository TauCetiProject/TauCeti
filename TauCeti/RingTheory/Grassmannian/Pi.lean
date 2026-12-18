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

import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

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

/-- The underlying submodule of a finite direct sum of points is the product of their
submodules. -/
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

section Component

variable [DecidableEq ι] (T : G(∑ i, k i, (∀ i, M i); R))
  (hs : ∀ x ∈ T.toSubmodule, ∀ i, Pi.single i (x i) ∈ T.toSubmodule)
  (hr : ∀ i p, rankAtStalk (R := R)
    (M i ⧸ T.toSubmodule.comap (LinearMap.single R M i)) p = k i)

/-- Recover the factor on axis `i` by restricting a coordinate-stable kernel to that axis. -/
noncomputable def piComponent (i : ι) : G(k i, M i; R) where
  toSubmodule := T.toSubmodule.comap (LinearMap.single R M i)
  finite_quotient :=
    Module.Finite.of_surjective
      (T.toSubmodule.mapQ _ (LinearMap.proj i) fun x hx ↦ by simpa using hs x hx i)
      (Submodule.mapQ_surjective _ _ _ _ (LinearMap.proj_surjective i))
  projective_quotient :=
    Projective.of_split
      ((T.toSubmodule.comap (LinearMap.single R M i)).mapQ T.toSubmodule
        (LinearMap.single R M i) le_rfl)
      (T.toSubmodule.mapQ _ (LinearMap.proj i) fun x hx ↦ by simpa using hs x hx i)
      (by rw [← Submodule.mapQ_comp]; ext x; simp)
  rankAtStalk_eq := hr i

/-- The underlying submodule of the `i`-th recovered factor is the restriction of the kernel to
axis `i`. -/
@[simp]
theorem toSubmodule_piComponent (i : ι) :
    (piComponent T hs hr i).toSubmodule = T.toSubmodule.comap (LinearMap.single R M i) :=
  (rfl)

/-- Summing the recovered factors reconstructs the original point. -/
@[simp]
theorem pi_piComponent : pi (piComponent T hs hr) = T := by
  apply Grassmannian.ext
  simp only [toSubmodule_pi, toSubmodule_piComponent]
  exact (Submodule.pi_comap_single_eq_iff _).2 hs

/-- Restricting a direct sum to the axes recovers its factors. -/
@[simp]
theorem piComponent_pi (P : ∀ i, G(k i, M i; R)) (hs hr) :
    piComponent (pi P) hs hr = P :=
  pi_inj.mp (pi_piComponent _ hs hr)

end Component

/-- A point lies in the image of `pi` iff its kernel contains `Pi.single i (x i)` for every
kernel element `x` and every `i`, and the quotient of each axis by its intersection with the
kernel has rank `k i` at every prime. -/
theorem mem_range_pi_iff [DecidableEq ι] (T : G(∑ i, k i, (∀ i, M i); R)) :
    T ∈ Set.range (pi (k := k)) ↔
      (∀ x ∈ T.toSubmodule, ∀ i, Pi.single i (x i) ∈ T.toSubmodule) ∧
      ∀ i p, rankAtStalk (R := R)
        (M i ⧸ T.toSubmodule.comap (LinearMap.single R M i)) p = k i := by
  constructor
  · rintro ⟨P, rfl⟩
    constructor
    · rw [← Submodule.pi_comap_single_eq_iff]
      simp
    · intro i p
      rw [toSubmodule_pi, Submodule.comap_single_pi _ (Set.mem_univ i), rankAtStalk_eq]
  · rintro ⟨hs, hr⟩
    exact ⟨piComponent T hs hr, pi_piComponent T hs hr⟩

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

/-- The direct-sum map on test-algebra points is injective: two families have the same
transported direct sum iff they are equal. -/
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
  rw [LinearMap.lTensor_rTensor_comm]
  exact rTensor_mem_map f (hx i)

/-- Recover the factors of a test-algebra point after distributing the tensor product. -/
noncomputable def piBaseChangeComponent (T : G(∑ i, k i, A ⊗[R] (∀ i, M i); A))
    (h : T ∈ Set.range (piBaseChange (k := k))) : ∀ i, G(k i, A ⊗[R] M i; A) :=
  let hc := (mem_range_pi_iff _).mp ((mem_range_piBaseChange_iff T).mp h)
  piComponent ((piRight R A A M).grassmannianCongr T) hc.1 hc.2

/-- The underlying submodule of the `i`-th recovered test-algebra factor is the restriction of
the transported kernel to axis `i`. -/
@[simp]
theorem toSubmodule_piBaseChangeComponent (T : G(∑ i, k i, A ⊗[R] (∀ i, M i); A))
    (h : T ∈ Set.range (piBaseChange (k := k))) (i : ι) :
    (piBaseChangeComponent T h i).toSubmodule =
      ((piRight R A A M).grassmannianCongr T).toSubmodule.comap
        (LinearMap.single A (fun j ↦ A ⊗[R] M j) i) := by
  simp only [piBaseChangeComponent, toSubmodule_piComponent]

/-- Taking the direct sum of the factors recovered from a test-algebra point `T` via a proof
`h` of membership in the direct-sum locus reconstructs `T`. -/
@[simp]
theorem piBaseChange_piBaseChangeComponent (T : G(∑ i, k i, A ⊗[R] (∀ i, M i); A))
    (h : T ∈ Set.range (piBaseChange (k := k))) :
    piBaseChange (piBaseChangeComponent T h) = T := by
  simp only [piBaseChangeComponent, piBaseChange, pi_piComponent,
    ← LinearEquiv.grassmannianCongr_symm, Equiv.symm_apply_apply]

/-- Recovering the factors of a direct sum `piBaseChange P` of test-algebra points, given a
proof `h` of membership in the direct-sum locus, yields `P`. -/
@[simp]
theorem piBaseChangeComponent_piBaseChange (P : ∀ i, G(k i, A ⊗[R] M i; A)) (h) :
    piBaseChangeComponent (piBaseChange P) h = P :=
  piBaseChange_inj.mp (piBaseChange_piBaseChangeComponent _ h)

/-- Extension of the test algebra preserves the direct-sum locus. -/
theorem map_mem_range_piBaseChange (f : A →ₐ[R] B)
    {T : G(∑ i, k i, A ⊗[R] (∀ i, M i); A)} (h : T ∈ Set.range (piBaseChange (k := k))) :
    map f T ∈ Set.range (piBaseChange (k := k)) := by
  obtain ⟨P, rfl⟩ := h
  exact ⟨_, (map_piBaseChange f P).symm⟩

/-- Recovering the factors commutes with extension of the test algebra. -/
theorem map_piBaseChangeComponent (f : A →ₐ[R] B)
    (T : G(∑ i, k i, A ⊗[R] (∀ i, M i); A)) (h : T ∈ Set.range (piBaseChange (k := k))) :
    (fun i ↦ map f (piBaseChangeComponent T h i)) =
      piBaseChangeComponent (map f T) (map_mem_range_piBaseChange f h) := by
  rw [← piBaseChange_inj, ← map_piBaseChange, piBaseChange_piBaseChangeComponent,
    piBaseChange_piBaseChangeComponent]

end Module.Grassmannian
