/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Tensor.Restricted.Factor

import TauCeti.Algebra.Module.Projective.Regular

/-!
# The local factors of an admissible restricted tensor product

Consider a nonzero restricted tensor product of projective modules over a commutative
semiring with cancellation away from zero. Smoothness of the product implies smoothness of
each factor. Over a noetherian ring with the same cancellation property, admissibility descends
as well if the compact open subgroups of the acting group are coinitial among open subgroups.

The acting group can be the restricted product itself, or a group mapping to it by a
homomorphism that induces the coinduced topology on the target, for example a quotient map.
In the latter case `Representation.IsSmooth.of_restrictedTensor_comp` and
`Representation.IsAdmissible.of_restrictedTensor_comp` assume smoothness and admissibility
respectively for the pulled-back action.

For an open subgroup of one factor, vary a single entry of a pure tensor through the
invariant vectors. One compact open subgroup of the acting group fixes all these tensors
after multiplying by a common nonzero scalar. For finite generation, continuity of the
homomorphism suffices. Smoothness of the factors is not required.

## References

* D. Flath, *Decomposition of representations into tensor products* (1979),
  §2, for restricted tensor products of representations.
-/

public section

noncomputable section

open Filter TauCeti TauCeti.RestrictedTensor
open scoped RestrictedProduct

namespace Representation

variable {ι : Type*} [DecidableEq ι]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  [∀ i, TopologicalSpace (G i)]
  {D : Type*} [Group D] [TopologicalSpace D] {p : D →* Πʳ i, [G i, K i]}

section Smooth

variable {R : Type*} [CommSemiring R]
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  {ρ : ∀ i, Representation R (G i) (W i)} {w : ∀ i, W i}
  {hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i}

/-- For projective modules over a commutative semiring with cancellation away from zero,
smoothness of a nonzero restricted tensor product pulled back along a homomorphism giving
the target its coinduced topology implies smoothness of every factor. -/
theorem IsSmooth.of_restrictedTensor_comp [IsCancelMulZero R] [∀ i, Module.Projective R (W i)]
    [Nontrivial (RestrictedTensor R W w)] [IsSmooth ((restrictedTensor ρ w hw).comp p)]
    (hp : Topology.IsCoinducing p) (j : ι) : IsSmooth (ρ j) := by
  have := IsSmooth.of_comp_isCoinducing (ρ := restrictedTensor ρ w hw) hp
  exact IsSmooth.of_restrictedTensor (hw := hw) j

-- Apply a linear map at one coordinate after fixing a pure tensor. The group element only
-- needs to fix the old and new entries at that coordinate, not the other entries separately.
omit [∀ i, TopologicalSpace (G i)] in
private theorem fixed_tprodUpdate (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite)
    (j : ι) (x : W j) (u : W j →ₗ[R] W j) (g : Πʳ i, [G i, K i])
    (hx : ρ j (g j) x = x) (hu : ρ j (g j) (u x) = u x)
    (ht : restrictedTensor ρ w hw g (tprodUpdate R f hf j x) = tprodUpdate R f hf j x) :
    restrictedTensor ρ w hw g (tprodUpdate R f hf j (u x)) = tprodUpdate R f hf j (u x) := by
  let φ := Function.update (fun i ↦ LinearMap.id (R := R) (M := W i)) j u
  have hφ : {i | φ i (w i) ≠ w i}.Finite := by
    refine (Set.finite_singleton j).subset fun i hi ↦ ?_
    by_contra h
    exact hi (by rw [show φ i = LinearMap.id from Function.update_of_ne h _ _]; rfl)
  have hleft : mapAlmost φ hφ (restrictedTensor ρ w hw g (tprodUpdate R f hf j x)) =
      restrictedTensor ρ w hw g (tprodUpdate R f hf j (u x)) := by
    rw [tprodUpdate_apply, tprodUpdate_apply, restrictedTensor_tprod, mapAlmost_tprod,
      restrictedTensor_tprod]
    congr 1
    funext i
    by_cases h : i = j
    · subst i
      simp only [φ, Function.update_self, hx, hu]
    · simp only [φ, Function.update_of_ne h, LinearMap.id_apply]
  rw [← hleft, ht, tprodUpdate_apply, mapAlmost_tprod, tprodUpdate_apply]
  congr 1
  funext i
  by_cases h : i = j
  · subst i
    simp only [φ, Function.update_self]
  · simp only [φ, Function.update_of_ne h, LinearMap.id_apply]

end Smooth

variable {R : Type*} [CommRing R]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
  {ρ : ∀ i, Representation R (G i) (W i)} {w : ∀ i, W i}
  {hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i}

variable [IsCancelMulZero R] [IsNoetherianRing R] [∀ i, Module.Projective R (W i)]
  [Nontrivial (RestrictedTensor R W w)]

/-- For projective modules over a noetherian ring with cancellation away from zero, assume
the pullback of their nonzero restricted tensor product along a continuous homomorphism is
admissible. If every open subgroup of the source contains a compact open one, the invariants
of any factor under any open subgroup are finitely generated. -/
theorem IsAdmissible.finite_invariants_of_restrictedTensor_comp
    [IsAdmissible ((restrictedTensor ρ w hw).comp p)] (hp : Continuous p)
    (hD : IsCoinitial {B : OpenSubgroup D | IsCompact (B : Set D)})
    (j : ι) (J : OpenSubgroup (G j)) :
    Module.Finite R (invariants ((ρ j).comp J.toSubgroup.subtype)) := by
  let P := invariants ((ρ j).comp J.toSubgroup.subtype)
  cases subsingleton_or_nontrivial P with
  | inl h => infer_instance
  | inr h =>
    obtain ⟨x, hx⟩ := exists_ne (0 : P)
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero R
      (show (x : W j) ≠ 0 from fun e ↦ hx (Subtype.ext e))
    obtain ⟨f, hf, hn⟩ := exists_forall_ne_zero R (w := w)
    -- Fix one nonzero local invariant inside a pure tensor.
    let σ : Representation R D (RestrictedTensor R W w) := (restrictedTensor ρ w hw).comp p
    let t := tprodUpdate R f hf j
    let U := J.comap ((RestrictedProduct.evalMonoidHom G j).comp p)
      ((RestrictedProduct.continuous_eval j).comp hp)
    let S : OpenSubgroup D :=
      ⟨σ.stabilizer (t x), IsSmooth.isOpen_stabilizer _⟩
    obtain ⟨B, hB, hBU⟩ := hD (U ⊓ S)
    have := IsAdmissible.finite_invariants (ρ := σ) B hB
    let Q := invariants (σ.comp B.toSubgroup.subtype)
    -- A rank-one operator in slot j replaces x by ℓ(x)y for every local invariant y.
    have hm (y : W j) (hy : y ∈ P) : t (ℓ x • y) ∈ Q := by
      refine (mem_invariants _ _).mpr fun g ↦ ?_
      have hg : p g.val j ∈ J := (hBU g.property).1
      have hfix : ρ j (p g.val j) y = y := (mem_invariants _ _).mp hy ⟨_, hg⟩
      exact fixed_tprodUpdate (hw := hw) f hf j x (ℓ.smulRight y) (p g.val)
        ((mem_invariants _ _).mp x.property ⟨_, hg⟩)
        (by rw [LinearMap.smulRight_apply, map_smul, hfix])
        ((mem_stabilizer (ρ := σ)).mp (hBU g.property).2)
    -- Only the local module needs cancellation by ℓ(x).
    let q := (t.comp (ℓ x • LinearMap.id)).restrict hm
    have hi : IsSMulRegular (W j) (ℓ x) :=
      IsLeftRegular.isSMulRegular_of_projective (mul_right_injective₀ hℓ)
    exact Module.Finite.of_injective q fun _ _ e ↦ Subtype.ext (hi
      (tprodUpdate_injective f hf j (fun i _ ↦ hn i) (congrArg Subtype.val e)))

/-- For projective modules over a noetherian ring with cancellation away from zero,
assume the action on the nonzero restricted tensor product pulled back along `p` is admissible.
If `p` gives the target its coinduced topology and each open subgroup of the source contains
a compact open one, every factor is admissible. -/
theorem IsAdmissible.of_restrictedTensor_comp
    [IsAdmissible ((restrictedTensor ρ w hw).comp p)] (hp : Topology.IsCoinducing p)
    (hD : IsCoinitial {B : OpenSubgroup D | IsCompact (B : Set D)})
    (j : ι) : IsAdmissible (ρ j) :=
  isAdmissible_iff.mpr ⟨IsSmooth.of_restrictedTensor_comp (hw := hw) hp j,
    fun J _ ↦ finite_invariants_of_restrictedTensor_comp (hw := hw) hp.continuous hD j J⟩

/-- For projective modules over a noetherian ring with cancellation away from zero,
if the nonzero restricted tensor product is admissible and compact open subgroups of the
restricted product are coinitial, every open subgroup of any factor has finitely generated
invariants. The open subgroup need not be compact. -/
theorem IsAdmissible.finite_invariants_of_restrictedTensor
    [IsAdmissible (restrictedTensor ρ w hw)]
    (hG : IsCoinitial {B : OpenSubgroup (Πʳ i, [G i, K i]) |
      IsCompact (B : Set (Πʳ i, [G i, K i]))})
    (j : ι) (J : OpenSubgroup (G j)) :
    Module.Finite R (invariants ((ρ j).comp J.toSubgroup.subtype)) := by
  have : IsAdmissible ((restrictedTensor ρ w hw).comp (MonoidHom.id _)) := by
    rw [MonoidHom.comp_id]
    infer_instance
  exact finite_invariants_of_restrictedTensor_comp (hw := hw) (p := MonoidHom.id _)
    continuous_id hG j J

/-- For projective modules over a noetherian ring with cancellation away from zero,
admissibility of a nonzero restricted tensor product descends to every factor if each open
subgroup of the restricted product contains a compact open one. -/
theorem IsAdmissible.of_restrictedTensor
    [IsAdmissible (restrictedTensor ρ w hw)]
    (hG : IsCoinitial {B : OpenSubgroup (Πʳ i, [G i, K i]) |
      IsCompact (B : Set (Πʳ i, [G i, K i]))})
    (j : ι) : IsAdmissible (ρ j) :=
  isAdmissible_iff.mpr ⟨IsSmooth.of_restrictedTensor (hw := hw) j,
    fun J _ ↦ finite_invariants_of_restrictedTensor (hw := hw) hG j J⟩

end Representation
