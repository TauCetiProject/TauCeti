/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Fiber
public import TauCeti.Topology.Algebra.Group.Generation.Basic

/-!
# Finiteness of nonabelian `H¹`

This file gives three finiteness statements for the continuous nonabelian first cohomology
`H¹(G, A)`, as they are used to show that sets of torsor classes are finite.

* Over a topologically finitely generated group `G`, a finite Hausdorff `G`-group `A` has finitely
  many continuous cocycles, so `H¹(G, A)` is finite. This is the nonabelian form of
  `TauCeti.IsTopologicallyFinitelyGenerated.finite_H1`.
* For a short exact sequence `1 → A' → A → A'' → 1` of topological `G`-groups, `H¹(G, A)` is finite
  if `H¹(G, A'')` is finite and `H¹(G, ₍c₎A')` is finite for every cocycle `c` of `A`.
* For a family of maps `H¹(G, A) → H¹(H i, B i)` induced by compatible pairs, such as restrictions
  to decomposition groups, every fibre of the family is finite if, for every cocycle `c` of `A`,
  the classes of `H¹(G, ₍c₎A)` with trivial images form a finite set.

## Main results

* `TauCeti.IsTopologicallyFinitelyGenerated.finite_nonabelianH1Cocycle` and
  `TauCeti.IsTopologicallyFinitelyGenerated.finite_nonabelianH1`: finitely many cocycles and
  classes for finite coefficients.
* `TauCeti.NonabelianH1.IsGroupExtension.finite_of_forall_finite_nonabelianH1_twistKer`:
  finiteness through a short exact sequence.
* `TauCeti.NonabelianH1.finite_setOf_forall_map_eq_of_twist`: a fibre is finite when the kernel of
  the twist by one of its cocycles is finite; `finite_setOf_forall_map_eq_of_forall_twist` is the
  form for all fibres.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.3–I.5.5 (twisting and the fibres of
  `H¹(G, A) → H¹(G, A'')`) and III.4.1 (finiteness of `H¹` with finite coefficients).
-/

public section

namespace TauCeti

section TopologicallyFinitelyGenerated

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group A]
  [TopologicalSpace A] [T2Space A] [Finite A] [MulDistribMulAction G A]

/-- **Finiteness of the continuous cocycles.** Over a topologically finitely generated group `G`,
there are finitely many continuous cocycles with values in a finite Hausdorff `G`-group. -/
theorem IsTopologicallyFinitelyGenerated.finite_nonabelianH1Cocycle
    (hG : IsTopologicallyFinitelyGenerated G) : Finite (NonabelianH1.Cocycle G A) := by
  obtain ⟨s, hs⟩ := isTopologicallyFinitelyGenerated_iff.1 hG
  refine Finite.of_injective (fun f : NonabelianH1.Cocycle G A ↦ fun x : s ↦ f x) fun f f' h ↦ ?_
  exact NonabelianH1.Cocycle.ext_of_topologicalClosure_closure_eq_top hs
    fun x hx ↦ congrFun h ⟨x, hx⟩

/-- **Finiteness of nonabelian `H¹`.** Over a topologically finitely generated group `G`,
`H¹(G, A)` is finite for every finite Hausdorff `G`-group `A`. -/
theorem IsTopologicallyFinitelyGenerated.finite_nonabelianH1
    (hG : IsTopologicallyFinitelyGenerated G) : Finite (NonabelianH1 G A) :=
  have := hG.finite_nonabelianH1Cocycle (A := A)
  Finite.of_surjective _ NonabelianH1.mk_surjective

end TopologicallyFinitelyGenerated

namespace NonabelianH1

namespace IsGroupExtension

variable {G A' A A'' : Type*} [Group G] [TopologicalSpace G]
  [Group A'] [TopologicalSpace A'] [MulDistribMulAction G A']
  [Group A] [TopologicalSpace A] [MulDistribMulAction G A] [IsTopologicalGroup A]
  [ContinuousSMul G A] [Group A''] [TopologicalSpace A''] [MulDistribMulAction G A'']
  {i : A' →ₜ* A} {p : A →ₜ* A''} (hE : IsGroupExtension G i p)
include hE

/-- **Finiteness through a short exact sequence.** Let `1 → A' → A → A'' → 1` be a short exact
sequence of topological `G`-groups. If `H¹(G, A'')` is finite and, for every cocycle `c` of `A`,
`H¹(G, ₍c₎A')` is finite for the twist `₍c₎A'` of `A'` by `c`, then `H¹(G, A)` is finite. -/
theorem finite_of_forall_finite_nonabelianH1_twistKer [Finite (NonabelianH1 G A'')]
    (h : ∀ c : Cocycle G A, Finite (NonabelianH1 G (Twist.ker c p hE.compatible_right))) :
    Finite (NonabelianH1 G A) := by
  have (b : NonabelianH1 G A'') :
      Finite {x // map (ContinuousMonoidHom.id G) p hE.compatible_right x = b} := by
    rcases isEmpty_or_nonempty {x // map (ContinuousMonoidHom.id G) p hE.compatible_right x = b}
      with hb | ⟨⟨x, rfl⟩⟩
    · infer_instance
    obtain ⟨c, rfl⟩ := mk_surjective x
    have := h c
    rw [map_mk]
    exact Finite.of_equiv _ (hE.orbitRelQuotientTwistEquiv c)
  exact Finite.of_equiv _
    (Equiv.sigmaFiberEquiv (map (ContinuousMonoidHom.id G) p hE.compatible_right))

end IsGroupExtension

variable {G A : Type*} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [IsTopologicalGroup A] [MulDistribMulAction G A]
  {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  {B : ι → Type*} [∀ i, Group (B i)] [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalGroup (B i)]
  [∀ i, MulDistribMulAction (H i) (B i)]

/-- **Finite fibres by twisting.** Let `(ψ i, φ i)` be a family of compatible pairs, with maps
`H¹(G, A) → H¹(H i, B i)`, and let `c` be a cocycle of `A`. Suppose that the classes of
`H¹(G, ₍c₎A)` whose images in all `H¹(H i, ₍φ i ∘ c ∘ ψ i₎(B i))` are the base point form a finite
set. Then the classes with the same images as the class of `c` for all `i` form a finite set. -/
theorem finite_setOf_forall_map_eq_of_twist (ψ : ∀ i, H i →ₜ* G) (φ : ∀ i, A →ₜ* B i)
    (hφ : ∀ i (g : H i) (a : A), φ i (ψ i g • a) = g • φ i a) (c : Cocycle G A)
    (hc : {y : NonabelianH1 G (Twist c) | ∀ i,
      map (ψ i) (Twist.map c (ψ i) (φ i) (hφ i)) (Twist.map_smul (ψ i) (φ i) (hφ i)) y =
        1}.Finite) :
    {x' | ∀ i, map (ψ i) (φ i) (hφ i) x' = map (ψ i) (φ i) (hφ i) (mk c)}.Finite := by
  refine (hc.image (ofTwistEquiv c)).subset fun x' hx' ↦
    ⟨(ofTwistEquiv c).symm x', fun i ↦ ?_, (ofTwistEquiv c).apply_symm_apply x'⟩
  have hx := hx' i
  rw [map_mk, ← ofTwistEquiv_one] at hx
  rw [← (ofTwistEquiv c).apply_symm_apply x', map_ofTwistEquiv] at hx
  exact (ofTwistEquiv _).injective hx

/-- **Finite fibres by twisting**, for all fibres: if the twisted kernels are finite for every
cocycle of `A`, then every fibre of `x ↦ (map (ψ i) (φ i) _ x)ᵢ` is finite. -/
theorem finite_setOf_forall_map_eq_of_forall_twist (ψ : ∀ i, H i →ₜ* G) (φ : ∀ i, A →ₜ* B i)
    (hφ : ∀ i (g : H i) (a : A), φ i (ψ i g • a) = g • φ i a)
    (hc : ∀ c : Cocycle G A, {y : NonabelianH1 G (Twist c) | ∀ i,
      map (ψ i) (Twist.map c (ψ i) (φ i) (hφ i)) (Twist.map_smul (ψ i) (φ i) (hφ i)) y = 1}.Finite)
    (x : NonabelianH1 G A) :
    {x' | ∀ i, map (ψ i) (φ i) (hφ i) x' = map (ψ i) (φ i) (hφ i) x}.Finite := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  exact finite_setOf_forall_map_eq_of_twist ψ φ hφ c (hc c)

end NonabelianH1

end TauCeti
