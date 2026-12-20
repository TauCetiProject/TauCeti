/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RepresentationTheory.BaseChange

/-!
# Galois groups under faithfully flat base change

Let a finitely generated group act by algebra automorphisms on `B/R`. If the fixed elements
come from `R`, the fixed elements after flat base change to `S` come from `S`. Faithfully flat
base change also preserves faithfulness of the action. This allows one to extend the base of
a ramified Galois extension of rings without assuming that the action defines an étale torsor.

We use `Algebra.TensorProduct.rightMulSemiringAction` on the second factor and
`Representation.mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg`
for the underlying linear representation.
-/

public section

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

variable (G R B S : Type*) [Group G] [Monoid.FG G] [CommRing R] [Ring B] [Algebra R B]
  [CommRing S] [Algebra R S] [MulSemiringAction G B]

/-- Flat scalar extension preserves the property that every fixed element is a scalar. -/
theorem TauCeti.Algebra.IsInvariant.baseChange [SMulCommClass G R B] [Module.Flat R S]
    [Algebra.IsInvariant R B G] :
    Algebra.IsInvariant S (S ⊗[R] B) G := by
  let ρ := Representation.ofDistribMulAction R G B
  refine ⟨fun z hz ↦ ?_⟩
  have hfix (g : G) : ρ.baseChange S g z = z := by
    suffices ∀ y : S ⊗[R] B, ρ.baseChange S g y = g • y from (this z).trans (hz g)
    intro y
    induction y with
    | tmul s b => simp [ρ]
    | add x y hx hy => rw [map_add, smul_add, hx, hy]
  obtain ⟨x, rfl⟩ := (ρ.mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg
    ρ.invariants (Representation.mem_invariants ρ)).2 hfix
  clear hz hfix
  induction x with
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + t, by rw [map_add, hs, ht, map_add]⟩
  | tmul s b =>
    obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := R) b.val
      ((Representation.mem_invariants ρ _).1 b.property)
    refine ⟨r • s, ?_⟩
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hr,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      Algebra.algebraMap_eq_smul_one, smul_tmul]

attribute [local instance] IsGaloisGroup.commutes in
/-- For the action through the second factor, faithfully flat extension of scalars preserves
a finitely generated Galois group in the sense of `IsGaloisGroup`. -/
theorem TauCeti.IsGaloisGroup.baseChange [Module.FaithfullyFlat R S] [h : IsGaloisGroup G R B] :
    IsGaloisGroup G S (S ⊗[R] B) := by
  have := h.isInvariant
  refine ⟨⟨fun {g g'} he ↦ h.faithful.eq_of_smul_eq_smul fun b ↦ ?_⟩, inferInstance,
    TauCeti.Algebra.IsInvariant.baseChange G R B S⟩
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) B
    (by simpa using he (1 ⊗ₜ[R] b : S ⊗[R] B))
