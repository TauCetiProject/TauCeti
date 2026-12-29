/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import TauCeti.RepresentationTheory.OfGL.UpperUnipotent
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

/-!
# Odd cohomology of a cyclic transvection group on the trace-zero adjoint

Let a finite cyclic group `G` with generator `g` act on `k²` by `ρ g = [[1, 1], [0, 1]]`.
When two is invertible in `k` and three is a non-zero-divisor, each odd cohomology group of
`G` on the trace-zero matrices is free of rank one over `k`. This includes the restriction
target for the exceptional class in `H¹(SL₂(𝔽₅), ad⁰)`, with coefficients extended to any
field of characteristic five.

Under the periodic resolution, `Rep.FiniteCyclicGroup.groupCohomologyAdZeroLinearEquivOdd`
sends the class of a matrix to its lower-left entry. Thus the class of the lower matrix unit
`f = [[0, 0], [1, 0]]` is a generator. The quotient map is Mathlib's
`Rep.FiniteCyclicGroup.groupCohomologyπOdd`, with surjectivity from
`Rep.FiniteCyclicGroup.groupCohomologyπOdd_surjective`.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemma 3.3.
-/

public section

universe u

open Matrix Matrix.GeneralLinearGroup TauCeti
open scoped MatrixGroups nonZeroDivisors

namespace Rep.FiniteCyclicGroup

section Norm

variable {k G : Type*} [CommRing k] [Group G] [Fintype G] (ρ : G →* GL (Fin 2) k)

private noncomputable def lowerLeft :
    LinearMap.ker (Rep.of (adZeroRepresentation ρ)).norm.asHom.hom.toLinearMap →ₗ[k] k :=
  entryLinearMap k k (1 : Fin 2) (0 : Fin 2) ∘ₗ
    (LinearMap.ker (traceLinearMap (Fin 2) k k)).subtype ∘ₗ (LinearMap.ker _).subtype

/-- If the image of `ρ` contains the standard upper transvection and two and three are
non-zero-divisors, every trace-zero matrix lies in the kernel of the adjoint norm. -/
theorem mem_ker_norm_adZero {g : G} (hu : ρ g = upperRightHom 1)
    (h2 : (2 : k) ∈ k⁰) (h3 : (3 : k) ∈ k⁰)
    (X : LinearMap.ker (traceLinearMap (Fin 2) k k)) :
    X ∈ LinearMap.ker (Rep.of (adZeroRepresentation ρ)).norm.asHom.hom.toLinearMap := by
  have h6 : (6 : k) ∈ k⁰ := by
    have h := mul_mem_nonZeroDivisors.2 ⟨h2, h3⟩
    norm_num at h
    exact h
  rw [LinearMap.mem_ker, Representation.IntertwiningMap.coe_toLinearMap, Rep.norm_apply,
    Rep.of_ρ, norm_adZeroRepresentation_eq_zero_of_upperRightHom ρ hu h6, LinearMap.zero_apply]

end Norm

section Kernel

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
  (ρ : G →* GL (Fin 2) k) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (hu : ρ g = upperRightHom 1) (h2 : IsUnit (2 : k))

include hu h2 in
private theorem ker_groupCohomologyπOdd_adZero (i : ℕ) (hi : Odd i) :
    LinearMap.ker (groupCohomologyπOdd (Rep.of (adZeroRepresentation ρ)) g hg i hi).hom =
      LinearMap.ker (lowerLeft ρ) := by
  ext X
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  exact (groupCohomologyπOdd_eq_zero_iff _ g hg i hi X).trans
    (mem_range_adZeroRepresentation_sub_one_iff_of_upperRightHom ρ hu h2 X.val)

end Kernel

/-- **Odd cyclic cohomology on the trace-zero adjoint of a transvection.** The lower-left
entry of a representative identifies the cohomology with the coefficient ring. -/
noncomputable def groupCohomologyAdZeroLinearEquivOdd {k G : Type u}
    [CommRing k] [CommGroup G] [Fintype G] (ρ : G →* GL (Fin 2) k) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hu : ρ g = upperRightHom 1)
    (h2 : IsUnit (2 : k)) (h3 : (3 : k) ∈ k⁰) (i : ℕ) (hi : Odd i) :
    groupCohomology (Rep.of (adZeroRepresentation ρ)) i ≃ₗ[k] k :=
  LinearMap.equivOfSurjectiveOfKerEq
    (groupCohomologyπOdd (Rep.of (adZeroRepresentation ρ)) g hg i hi).hom (lowerLeft ρ)
    (groupCohomologyπOdd_surjective _ g hg i hi)
    (fun x ↦ ⟨⟨⟨!![0, 0; x, 0], by simp⟩, mem_ker_norm_adZero ρ hu h2.mem_nonZeroDivisors h3 _⟩,
      by simp [lowerLeft]⟩)
    (ker_groupCohomologyπOdd_adZero ρ g hg hu h2 i hi)

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
  (ρ : G →* GL (Fin 2) k) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (hu : ρ g = upperRightHom 1) (h2 : IsUnit (2 : k)) (h3 : (3 : k) ∈ k⁰)

/-- The cohomology class represented by `X` has coordinate `X₁₀`. -/
theorem groupCohomologyAdZeroLinearEquivOdd_groupCohomologyπOdd (i : ℕ) (hi : Odd i)
    (X : LinearMap.ker (Rep.of (adZeroRepresentation ρ)).norm.asHom.hom.toLinearMap) :
    groupCohomologyAdZeroLinearEquivOdd ρ g hg hu h2 h3 i hi
        (groupCohomologyπOdd (Rep.of (adZeroRepresentation ρ)) g hg i hi X) =
      (X.val : Matrix (Fin 2) (Fin 2) k) 1 0 := by
  rw [groupCohomologyAdZeroLinearEquivOdd]
  apply LinearMap.equivOfSurjectiveOfKerEq_apply

open _root_.groupCohomology in
/-- In degree one, the coordinate of a cocycle class is the lower-left entry of its
value at the generator. -/
@[simp]
theorem groupCohomologyAdZeroLinearEquivOdd_H1π
    (c : cocycles₁ (Rep.of (adZeroRepresentation ρ))) :
    groupCohomologyAdZeroLinearEquivOdd ρ g hg hu h2 h3 1 odd_one (H1π _ c) =
      (c g : Matrix (Fin 2) (Fin 2) k) 1 0 := by
  let A := Rep.of (adZeroRepresentation ρ)
  let X : LinearMap.ker A.norm.asHom.hom.toLinearMap :=
    ⟨c g, mem_ker_norm_adZero ρ hu h2.mem_nonZeroDivisors h3 (c g)⟩
  have hc : partialNormCocycle A g hg X = c := by
    apply cocycles₁_ext_of_closure_eq_top (s := {g})
    · rw [← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff']
      exact hg
    rintro x (hx : x = g)
    subst x
    simpa [X] using partialNormCocycle_apply_pow A g hg X 1
  have h := groupCohomologyAdZeroLinearEquivOdd_groupCohomologyπOdd ρ g hg hu h2 h3 1 odd_one X
  rw [groupCohomologyπOdd_one_apply, hc] at h
  exact h

/-- The inverse sends `x` to the class of `x f`, where `f` is the lower matrix unit. -/
@[simp]
theorem groupCohomologyAdZeroLinearEquivOdd_symm_apply (i : ℕ) (hi : Odd i) (x : k) :
    (groupCohomologyAdZeroLinearEquivOdd ρ g hg hu h2 h3 i hi).symm x =
      groupCohomologyπOdd (Rep.of (adZeroRepresentation ρ)) g hg i hi
        ⟨⟨!![0, 0; x, 0], by simp⟩,
          by apply mem_ker_norm_adZero ρ hu h2.mem_nonZeroDivisors h3⟩ := by
  rw [LinearEquiv.symm_apply_eq, groupCohomologyAdZeroLinearEquivOdd_groupCohomologyπOdd]
  simp

end Rep.FiniteCyclicGroup
