/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Pure

/-!
# Restriction of Weil–Deligne parameters with values in an affine group

Let `(φ, N)` be a Weil–Deligne parameter for `W`, `deg` and `q` with values in an affine group `G`
(`TauCeti.GroupWeilDeligneParameter`), and let `ι : W' →* W` be a continuous homomorphism of groups
with degree maps satisfying `deg (ι w) = f · deg' w`. The **restriction** `(φ ∘ ι, N)` is a
parameter for `W'` with `q ^ f` in place of `q`. For the Weil group of a finite extension of local
fields, `f` is the residue degree. Restriction commutes with composition with algebraic
representations, with morphisms of groups, with conjugation and with the passage from linear
parameters to parameters with values in `GLₙ`. For `f ≠ 0` it preserves and reflects purity when the
elements of degree `0` have finite image and both groups contain a geometric Frobenius lift.

## Main definitions

* `TauCeti.GroupWeilDeligneParameter.restrict`: restriction along `ι : W' →* W`.

## Main results

* `TauCeti.GroupWeilDeligneParameter.algebraicComp_restrict`,
  `TauCeti.GroupWeilDeligneParameter.map_restrict`: compatibility with representations and with
  morphisms of groups.
* `TauCeti.GroupWeilDeligneParameter.conj_restrict`,
  `TauCeti.GroupWeilDeligneParameter.ofLinear_restrict`: compatibility with conjugation and with the
  parameter with values in `GLₙ` of a linear parameter.
* `TauCeti.GroupWeilDeligneParameter.isPure_restrict_iff`: for `f ≠ 0`, purity is invariant under
  restriction if the elements of degree `0` have finite image and both groups contain a geometric
  Frobenius lift.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3.
-/

public section

noncomputable section

namespace TauCeti.GroupWeilDeligneParameter

variable {E W W' H : Type*} [Field E] [Group W] [TopologicalSpace W] [Group W']
  [TopologicalSpace W'] [CommRing H] [HopfAlgebra E H] {deg : W →* Multiplicative ℤ}
  {deg' : W' →* Multiplicative ℤ} {q : ℕ}

/-- The **restriction** of a Weil–Deligne parameter with values in an affine group along a
continuous homomorphism `ι : W' →* W` with `deg (ι w) = f · deg' w`: the parameter `(φ ∘ ι, N)` for
`W'`, with `q ^ f` in place of `q`. -/
def restrict (ι : W' →* W) (hι : Continuous ι) (f : ℕ)
    (hf : ∀ w, (deg (ι w)).toAdd = f * (deg' w).toAdd) (D : GroupWeilDeligneParameter E W H deg q) :
    GroupWeilDeligneParameter E W' H deg' (q ^ f) where
  φ := D.φ.comp ι
  isOpen_ker := WeilDeligneParameter.isOpen_ker_comp D.isOpen_ker hι
  N := D.N
  exists_iterate_N := D.exists_iterate_N
  adDerivation_N w := by
    rw [MonoidHom.comp_apply, D.adDerivation_N, hf, Nat.cast_pow, zpow_mul, zpow_natCast]

variable {ι : W' →* W} {hι : Continuous ι} {f : ℕ}
  {hf : ∀ w, (deg (ι w)).toAdd = f * (deg' w).toAdd} (D : GroupWeilDeligneParameter E W H deg q)

@[simp]
theorem restrict_φ_apply (w : W') : (D.restrict ι hι f hf).φ w = D.φ (ι w) :=
  (rfl)

@[simp]
theorem restrict_N : (D.restrict ι hι f hf).N = D.N :=
  (rfl)

variable [SeparatelyContinuousMul W] [SeparatelyContinuousMul W']

/-- The composite of a restriction with an algebraic representation is the restriction of the
composite. -/
@[simp]
theorem algebraicComp_restrict (M : Type*) [AddCommGroup M] [Module E M] [Comodule E H M]
    [FiniteDimensional E M] :
    (D.restrict ι hι f hf).algebraicComp M = (D.algebraicComp M).restrict ι hι f hf :=
  WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp) (by simp)

/-- The image of a restriction under a morphism of affine groups is the restriction of the image. -/
@[simp]
theorem map_restrict {H' : Type*} [CommRing H'] [HopfAlgebra E H'] (g : H' →ₐc[E] H) :
    (D.restrict ι hι f hf).map g = (D.map g).restrict ι hι f hf :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp) (by simp)

/-- The conjugate of a restriction by a point of the group is the restriction of the conjugate. -/
@[simp]
theorem conj_restrict (g : WithConv (H →ₐ[E] E)) :
    (D.restrict ι hι f hf).conj g = (D.conj g).restrict ι hι f hf :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp) (by simp)

/-- The parameter with values in `GLₙ` of the restriction of a linear parameter is the restriction
of its parameter with values in `GLₙ`. -/
@[simp]
theorem ofLinear_restrict {V : Type*} [AddCommGroup V] [Module E V] {n : ℕ}
    (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V) :
    ofLinear (D.restrict ι hι f hf) b = (ofLinear D b).restrict ι hι f hf :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by
    rw [ofLinear_φ, restrict_φ_apply, ofLinear_φ]
    exact congrArg _ (Units.ext (by simp))) (by simp)

variable {D}

/-- **Purity is invariant under restriction.** Let `ι : W' → W` multiply degrees by `f ≠ 0` and let
both groups contain a geometric Frobenius lift. If the elements of degree `0` have finite image,
then the parameter is pure exactly when its restriction, a parameter for `q ^ f`, is. -/
theorem isPure_restrict_iff [Algebra ℚ E] (hfin : (D.φ '' (deg.ker : Set W)).Finite) {Φ : W}
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (hf0 : f ≠ 0) {Φ' : W'}
    (hΦ' : deg' Φ' = Multiplicative.ofAdd (-1)) : (D.restrict ι hι f hf).IsPure ↔ D.IsPure := by
  simp only [isPure_iff_forall_comodule]
  refine forall_congr' fun M ↦ forall₄_congr fun _ _ _ _ ↦ ?_
  rw [algebraicComp_restrict, WeilDeligneParameter.isPure_restrict_iff ?_ hΦ hf0 hΦ']
  refine (hfin.image (Comodule.basePointsRepresentation M)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨D.φ w, ⟨w, hw, rfl⟩, (D.algebraicComp_r M w).symm⟩

end TauCeti.GroupWeilDeligneParameter
