/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Torsor.Basic
public import TauCeti.RingTheory.Invariant.IterTensorToPi
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log

/-!
# The Galois isomorphisms of a finite étale torsor

Let `B` be a finite étale `G`-torsor over `A` (`TauCeti.Algebra.IsFiniteEtaleTorsor G A B`). Then
`Spec B ×_{Spec A} Spec B` is the disjoint union of `|G|` copies of `Spec B`, and more generally
the `(k + 1)`-fold fibre power of `Spec B` over `Spec A` is the disjoint union of `|G|^k` copies.
This file packages these identifications as algebra isomorphisms:

* `TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G A B : B ⊗[A] B ≃ₐ[B] (G → B)`, the Galois
  isomorphism `b ⊗ b' ↦ (g ↦ b * g • b')`;
* `TauCeti.Algebra.IsFiniteEtaleTorsor.cyclicGaloisMap A B hg hn : B ⊗[A] B ≃ₐ[B] (Fin n → B)`, the
  Galois isomorphism `b ⊗ b' ↦ (i ↦ b * gⁱ • b')` for a cyclic group with generator `g` of
  order `n`;
* `TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMapBaseChange G A B C : C ⊗[A] B ≃ₐ[C] (G → C)`, its
  base change `c ⊗ b ↦ (g ↦ c * g • b)` to a `B`-algebra `C`
  (`TauCeti.Algebra.IsFiniteEtaleTorsor.bijective_productLeftAlgHom_pow` is the form with the powers
  of a semilinear automorphism of `C`, for a cyclic group `G`);
* `TauCeti.Algebra.IsFiniteEtaleTorsor.iterGaloisMap G A B k :
  (⨂[A] _ : Fin (k + 1), B) ≃ₐ[A] ((Fin k → G) → B)`, the iterated Galois isomorphism
  `b₀ ⊗ b₁ ⊗ ⋯ ⊗ bₖ ↦ ((gᵢ)ᵢ ↦ b₀ * ∏ i, gᵢ • bᵢ₊₁)`.

The cases `k = 0, 1, 2` of the iterated isomorphism describe the cover, its fibre square and its
fibre cube, the rings on which descent data along a torsor live. Each group coordinate is measured
from the zeroth tensor factor (vertex coordinates): on spectra the copy indexed by
`(g₀, …, gₖ₋₁)` consists of the points `(x, g₀⁻¹ • x, …, gₖ₋₁⁻¹ • x)`.

## References

* S. U. Chase, D. K. Harrison and A. Rosenberg, *Galois theory and Galois cohomology of
  commutative rings*, Mem. Amer. Math. Soc. **52** (1965), 15–33, §1.
* P. Scholze, *Étale cohomology of diamonds*, Lemma 15.3 and the proof of Proposition 15.4.
-/

public section

open TensorProduct PiTensorProduct

namespace TauCeti.Algebra.IsFiniteEtaleTorsor

variable (G A B : Type*) [Group G] [Finite G] [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [h : IsFiniteEtaleTorsor G A B]

/-- The Galois isomorphism `B ⊗[A] B ≃ₐ[B] (G → B)`, `b ⊗ b' ↦ (g ↦ b * g • b')`, of a finite
étale `G`-torsor: `Spec B ×_{Spec A} Spec B` is the disjoint union of `|G|` copies of `Spec B`. -/
noncomputable def galoisMap : B ⊗[A] B ≃ₐ[B] (G → B) :=
  AlgEquiv.ofBijective _ h.bijective_tensorToPi

variable {G A B}

/-- The underlying map of `galoisMap` is the Galois map `TauCeti.MulSemiringAction.tensorToPi`. -/
theorem coe_galoisMap : ⇑(galoisMap G A B) = MulSemiringAction.tensorToPi A B G := (rfl)

@[simp]
theorem galoisMap_tmul (b b' : B) (g : G) : galoisMap G A B (b ⊗ₜ b') g = b * g • b' := by
  simp [coe_galoisMap]

section Cyclic

variable {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g) {n : ℕ} [NeZero n] (hn : orderOf g = n)

variable (A B) in
/-- **The Galois isomorphism of a cyclic torsor**, `b ⊗ b' ↦ (i ↦ b * gⁱ • b')` for a generator `g`
of the group: `TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap` indexed by the powers of `g`. -/
noncomputable def cyclicGaloisMap : B ⊗[A] B ≃ₐ[B] (Fin n → B) :=
  (galoisMap G A B).trans (AlgEquiv.piCongrLeft' B (fun _ ↦ B) (cyclicPowEquiv g hg hn).symm)

@[simp]
theorem cyclicGaloisMap_tmul (b b' : B) (i : Fin n) :
    cyclicGaloisMap A B hg hn (b ⊗ₜ b') i = b * g ^ (i : ℕ) • b' := by
  simp [cyclicGaloisMap]

end Cyclic

section Algebra

variable (C : Type*) [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

variable (G A B) in
/-- The Galois isomorphism `C ⊗[A] B ≃ₐ[C] (G → C)`, `c ⊗ b ↦ (g ↦ c * g • b)`, for an algebra `C`
over a finite étale `G`-torsor `B`: the torsor is trivial over `Spec C`, because it is trivial over
`Spec B`. It is the base change of `galoisMap` along `B → C`. -/
noncomputable def galoisMapBaseChange : C ⊗[A] B ≃ₐ[C] (G → C) :=
  have := Fintype.ofFinite G
  have := Classical.decEq G
  (_root_.Algebra.TensorProduct.cancelBaseChange A B C C B).symm.trans <|
    (_root_.Algebra.TensorProduct.congr .refl (galoisMap G A B)).trans <|
      _root_.Algebra.TensorProduct.piScalarRight B C C G

@[simp]
theorem galoisMapBaseChange_tmul (c : C) (b : B) (g : G) :
    galoisMapBaseChange G A B C (c ⊗ₜ b) g = c * algebraMap B C (g • b) := by
  simp [galoisMapBaseChange, _root_.Algebra.smul_def, mul_comm]

/-- **A finite étale torsor splits over its own algebras.** For an algebra `C` over a finite étale
`G`-torsor `B` over `A`, the maps `b ↦ g • b` from `B` to `C`, for `g : G`, identify `C ⊗[A] B` with
the product of copies of `C`. -/
theorem bijective_productLeftAlgHom_pi :
    Function.Bijective (_root_.Algebra.TensorProduct.productLeftAlgHom
      (_root_.Algebra.ofId C (G → C)) (AlgHom.pi fun g ↦
        (IsScalarTower.toAlgHom A B C).comp (MulSemiringAction.toAlgHom A B g))) := by
  convert (galoisMapBaseChange G A B C).bijective
  ext x g
  induction x with
  | tmul c b => simp [_root_.Algebra.ofId_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- For `C = B` the isomorphism `galoisMapBaseChange` is `galoisMap`. -/
theorem galoisMapBaseChange_self : galoisMapBaseChange G A B B = galoisMap G A B := by
  ext x g
  induction x using TensorProduct.inductionOn with
  | tmul c b => simp
  | add x y hx hy => simp [hx, hy]

/-- **Splitting a cyclic torsor by a semilinear automorphism.** Let `B` be a finite étale torsor
over `A` under a cyclic group with generator `g`, let `C` be a `B`-algebra and let `τ` be an
automorphism of `C` over `A` which extends the action of `g` on `B`. Then the maps
`b ⊗ c ↦ b * τ ^ i c`, for `0 ≤ i < orderOf g`, identify `B ⊗[A] C` with a power of `C`. -/
theorem bijective_productLeftAlgHom_pow {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (τ : C ≃ₐ[A] C) (hτ : ∀ b, τ (algebraMap B C b) = algebraMap B C (g • b)) :
    Function.Bijective fun (x : B ⊗[A] C) (i : Fin (orderOf g)) ↦
      _root_.Algebra.TensorProduct.productLeftAlgHom (_root_.Algebra.ofId B C)
        ((τ ^ (i : ℕ) : C ≃ₐ[A] C) : C →ₐ[A] C) x := by
  have hpow (n : ℕ) (b : B) : (⇑τ)^[n] (algebraMap B C b) = algebraMap B C (g ^ n • b) := by
    rw [← smul_iterate_apply]
    exact (Function.Semiconj.iterate_right (fun b ↦ (hτ b).symm) n b).symm
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  let r : Fin (orderOf g) ≃ G := (cyclicPowEquiv g hg rfl).trans (.inv G)
  -- `b * τ ^ i c` is the value at `τ ^ i` of `g ^ (-i) • b * c`, a coordinate of the Galois
  -- isomorphism of `C ⊗[A] B`.
  convert ((Equiv.piCongrRight fun i : Fin (orderOf g) ↦ (τ ^ (i : ℕ)).toEquiv).bijective.comp
    (r.arrowCongr (.refl C)).symm.bijective).comp
      ((_root_.Algebra.TensorProduct.comm A B C).trans
        ((galoisMapBaseChange G A B C).restrictScalars A)).bijective using 1
  ext x i
  induction x using TensorProduct.inductionOn with
  | tmul b c =>
    simp [r, hpow, _root_.Algebra.ofId_apply, mul_comm]
  | add x y hx hy => simp_all

end Algebra

variable (G A B) in
/-- The iterated Galois isomorphism `B^{⊗(k+1)} ≃ₐ[A] (G^k → B)` of a finite étale `G`-torsor,
`b₀ ⊗ b₁ ⊗ ⋯ ⊗ bₖ ↦ ((gᵢ)ᵢ ↦ b₀ * ∏ i, gᵢ • bᵢ₊₁)`: the `(k + 1)`-fold fibre power of
`Spec B` over `Spec A` is the disjoint union of `|G|^k` copies of `Spec B`. -/
noncomputable def iterGaloisMap (k : ℕ) : (⨂[A] _ : Fin (k + 1), B) ≃ₐ[A] ((Fin k → G) → B) :=
  AlgEquiv.ofBijective _ (MulSemiringAction.iterTensorToPi_bijective h.bijective_tensorToPi k)

/-- The underlying map of `iterGaloisMap` is `TauCeti.MulSemiringAction.iterTensorToPi`. -/
theorem coe_iterGaloisMap (k : ℕ) :
    ⇑(iterGaloisMap G A B k) = MulSemiringAction.iterTensorToPi A B G k := (rfl)

/-- The iterated Galois isomorphism on a pure tensor `b₀ ⊗ b₁ ⊗ ⋯ ⊗ bₖ`. -/
@[simp]
theorem iterGaloisMap_tprod {k : ℕ} (b : Fin (k + 1) → B) (g : Fin k → G) :
    iterGaloisMap G A B k (tprod A b) g = b 0 * ∏ i, g i • b i.succ := by
  simp [coe_iterGaloisMap]

end TauCeti.Algebra.IsFiniteEtaleTorsor
