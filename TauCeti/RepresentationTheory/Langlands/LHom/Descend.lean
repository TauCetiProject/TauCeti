/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Inflation
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible

/-!
# Descent of L-homomorphisms to a quotient

Let `N` be a normal subgroup of a topological group `W`, and let `W` act on two affine groups `G₁`
and `G₂` through `W ⧸ N`. An L-homomorphism `(f, a)` from `G₁(E) ⋊ W` to `G₂(E) ⋊ W` whose cocycle
`a` is trivial on `N` induces an L-homomorphism from `G₁(E) ⋊ (W ⧸ N)` to `G₂(E) ⋊ (W ⧸ N)`, its
*descent*. The descents are compatible with identities, composition and conjugation, and the descent
of an admissible L-homomorphism is admissible.

The main example is the Weil group `W` of a nonarchimedean local field with its inertia group `N`.
The L-homomorphisms with cocycle trivial on `N` are the unramified ones
(`TauCeti.Langlands.LHom.isUnramifiedOn_pointHom_iff`), and their descents act on the classes over a
Frobenius element of `W ⧸ N`. On points, descent is also defined for homomorphisms of L-groups that
are not given by an L-homomorphism (`TauCeti.Langlands.LGroup.IsUnramifiedOn.descend`).

As in `TauCeti/GroupTheory/CrossedCocycle/Inflation.lean`, the actions of `W ⧸ N` are given with
hypotheses that they induce the actions of `W`.

## Main definitions

* `TauCeti.Langlands.LHom.descend`: the descent.

## Main results

* `TauCeti.Langlands.LHom.pointHom_descend_map`: the point homomorphism of the descent is induced by
  that of the L-homomorphism.
* `TauCeti.Langlands.LHom.descend_id`, `TauCeti.Langlands.LHom.descend_comp`,
  `TauCeti.Langlands.LHom.descend_smul`: identities, composites and conjugates.
* `TauCeti.Langlands.LHom.isAdmissible_descend_iff`: the descent is admissible exactly when the
  L-homomorphism is.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §15.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

section CommRing

variable {E : Type u} [CommRing E] [TopologicalSpace E] {A B C : _root_.CommHopfAlgCat.{u} E}
  {W : Type*} [Group W] [TopologicalSpace W] {N : Subgroup W} [N.Normal]
  {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C}
  {σ' : W ⧸ N →* Aut A} {τ' : W ⧸ N →* Aut B} {υ' : W ⧸ N →* Aut C}
  (hσ : ∀ w : W, σ' w = σ w) (hτ : ∀ w : W, τ' w = τ w) (hυ : ∀ w : W, υ' w = υ w)

/-- **Descent of an L-homomorphism** `(f, a)` with `a` trivial on the normal subgroup `N` of `W`:
the L-homomorphism `(f, w N ↦ a(w))` over `W ⧸ N`. The actions `σ'` and `τ'` of `W ⧸ N` induce the
actions `σ` and `τ` of `W`. -/
def descend (φ : LHom σ τ) (h : N ≤ φ.cocycle.ker) : LHom σ' τ' where
  hom := φ.hom
  cocycle := φ.cocycle.descend (fun w ↦ pointsAction_congr (hτ w) E) fun _ hw ↦
    CrossedCocycle.mem_ker.1 (h hw)
  continuous_cocycle := (CrossedCocycle.continuous_descend_iff _ _).2 φ.continuous_cocycle
  cocycle_smul q := by
    induction q using QuotientGroup.induction_on with | H w =>
    rw [CrossedCocycle.descend_apply, hσ, hτ, φ.cocycle_smul]

variable (φ : LHom σ τ) (h : N ≤ φ.cocycle.ker)

@[simp]
theorem descend_hom : (φ.descend hσ hτ h).hom = φ.hom :=
  (rfl)

@[simp]
theorem descend_cocycle_mk (w : W) : (φ.descend hσ hτ h).cocycle w = φ.cocycle w :=
  CrossedCocycle.descend_apply ..

/-- The descent is the only L-homomorphism over `W ⧸ N` with the given homomorphism of affine groups
and the given values on `W`. -/
theorem eq_descend {ψ : LHom σ' τ'} (hom_eq : ψ.hom = φ.hom)
    (cocycle_eq : ∀ w : W, ψ.cocycle w = φ.cocycle w) : ψ = φ.descend hσ hτ h :=
  LHom.ext hom_eq <| CrossedCocycle.ext fun q ↦ by
    induction q using QuotientGroup.induction_on with | H w =>
    rw [cocycle_eq, descend_cocycle_mk]

/-- The descent of the identity is the identity. -/
@[simp]
theorem descend_id (h : N ≤ (LHom.id σ).cocycle.ker) :
    (LHom.id σ).descend hσ hσ h = LHom.id σ' :=
  (eq_descend hσ hσ _ h (by simp) fun w ↦ by simp).symm

section Semiring

variable [IsTopologicalSemiring E]

/-- **The point homomorphism of the descent** is induced by the point homomorphism of the
L-homomorphism. -/
@[simp]
theorem pointHom_descend_map (x : LGroup σ E) :
    (φ.descend hσ hτ h).pointHom
        (LGroup.map (σ' := σ') (𝟙 A) (QuotientGroup.mk' N) (fun w ↦ by simp [hσ]) E x) =
      LGroup.map (σ' := τ') (𝟙 B) (QuotientGroup.mk' N) (fun w ↦ by simp [hτ]) E (φ.pointHom x) :=
  SemidirectProduct.ext (by simp) (by simp)

omit [N.Normal] in
/-- The composite of two L-homomorphisms with cocycles trivial on `N` has a cocycle that is trivial
on `N`. -/
theorem le_ker_cocycle_comp {ψ : LHom τ υ} {φ : LHom σ τ} (hψ : N ≤ ψ.cocycle.ker)
    (hφ : N ≤ φ.cocycle.ker) : N ≤ (ψ.comp φ).cocycle.ker := fun w hw ↦ by
  rw [CrossedCocycle.mem_ker, comp_cocycle_apply, CrossedCocycle.mem_ker.1 (hφ hw),
    CrossedCocycle.mem_ker.1 (hψ hw), map_one, one_mul]

/-- **The descent of a composite** is the composite of the descents. -/
theorem descend_comp (ψ : LHom τ υ) (hψ : N ≤ ψ.cocycle.ker) :
    (ψ.comp φ).descend hσ hυ (le_ker_cocycle_comp hψ h) =
      (ψ.descend hτ hυ hψ).comp (φ.descend hσ hτ h) :=
  (eq_descend hσ hυ _ _ (by simp) fun w ↦ by simp).symm

section Conj

variable [SeparatelyContinuousMul (LGroup τ E)]

omit [N.Normal] in
/-- If `N` acts trivially on the target, then the cocycle of a conjugate of `φ` is trivial on `N`
exactly when the cocycle of `φ` is. -/
theorem le_ker_cocycle_smul_iff (hN : N ≤ τ.ker) (g : WithConv (B →ₐ[E] E)) :
    N ≤ (g • φ).cocycle.ker ↔ N ≤ φ.cocycle.ker := by
  have hN' := hN.trans (ker_le_ker_pointsAction τ E)
  simp only [IsMemLE.le_iff_mem_imp_mem, CrossedCocycle.mem_ker, smul_cocycle]
  refine ⟨fun hg w hw ↦ ?_, fun hφ w ↦ CrossedCocycle.smul_apply_eq_one_of_mem hN' (@hφ) g⟩
  simpa using CrossedCocycle.smul_apply_eq_one_of_mem hN' (@hg) g⁻¹ hw

/-- **The descent of a conjugate** is the conjugate of the descent. -/
@[simp]
theorem descend_smul [SeparatelyContinuousMul (LGroup τ' E)] (g : WithConv (B →ₐ[E] E))
    (hg : N ≤ (g • φ).cocycle.ker) :
    (g • φ).descend hσ hτ hg = g • φ.descend hσ hτ
      ((φ.le_ker_cocycle_smul_iff (QuotientGroup.le_ker_of_forall_eq hτ) g).1 hg) :=
  (eq_descend hσ hτ _ _ (by simp) fun w ↦ by
    simp [pointsAction_congr (hτ w) E]).symm

end Conj

end Semiring

end CommRing

section Field

variable {E : Type u} [Field E] [CharZero E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W] {N : Subgroup W}
  [N.Normal] {σ : W →* Aut A} {τ : W →* Aut B} {σ' : W ⧸ N →* Aut A} {τ' : W ⧸ N →* Aut B}
  [Finite τ.range] [Finite τ'.range]

/-- **The descent is admissible exactly when the L-homomorphism is.** -/
@[simp]
theorem isAdmissible_descend_iff (hσ : ∀ w : W, σ' w = σ w) (hτ : ∀ w : W, τ' w = τ w)
    (φ : LHom σ τ) (h : N ≤ φ.cocycle.ker) :
    (φ.descend hσ hτ h).IsAdmissible ↔ φ.IsAdmissible := by
  obtain rfl : τ'.comp (QuotientGroup.mk' N) = τ := MonoidHom.ext hτ
  rw [isAdmissible_iff, isAdmissible_iff, QuotientGroup.mk_surjective.forall]
  refine forall_congr' fun w ↦ ?_
  have := φ.pointHom_descend_map hσ hτ h (inr w)
  rw [LGroup.map_inr, QuotientGroup.mk'_apply] at this
  rw [this, LGroup.isSemisimple_map_id_left_iff]

end Field

end TauCeti.Langlands.LHom
