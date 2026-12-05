/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Defs
public import TauCeti.RingTheory.DominantDimension.Basic

import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Ext
import TauCeti.RingTheory.MatlisDuality.ArtinAlgebra
import TauCeti.RingTheory.Morita.Tachikawa.Basic
import TauCeti.RingTheory.Morita.Tachikawa.Ext

/-!
# Left–right symmetry of dominant dimension

An Artin algebra `Γ` has the same dominant dimension as its opposite `Γᵐᵒᵖ`
(`TauCeti.dominantDimension_mulOpposite`, Tachikawa).

* Dominant dimension at least `1`: the regular left module embeds into a projective-injective
  module exactly when the regular right module does. An embedding on the left gives a faithful
  finitely generated projective-injective module; its Matlis dual is again faithful and
  projective-injective, and a finite power of this dual contains the regular right module.
* Dominant dimension at least `n + 2`: by the Morita–Tachikawa correspondence `Γ` is the
  endomorphism algebra of a generator-cogenerator `M` over an Artin algebra `B`, and
  `Γᵐᵒᵖ` is the endomorphism algebra of its Matlis dual `D M` over `Bᵐᵒᵖ`. By Müller's theorem
  `dom.dim End_B(M) ≥ n + 2` exactly when `Ext^{i+1}_B(M, M) = 0` for `i < n`, and Matlis duality
  identifies `Ext^{i+1}_B(M, M)` with `Ext^{i+1}_{Bᵐᵒᵖ}(D M, D M)`.

## Main results

* `TauCeti.one_le_dominantDimension_mulOpposite_iff`: an Artin algebra has positive right dominant
  dimension exactly when it has positive left dominant dimension.
* `TauCeti.dominantDimension_mulOpposite`: an Artin algebra has the same left and right dominant
  dimension.

## References

* K. Morita, *Noetherian QF-3 rings and two-sided quasi-Frobenius maximal quotient rings*,
  Proc. Japan Acad. 46 (1970), 837–840, Theorem 1. The proof here uses the Matlis dual of a
  finitely generated projective-injective module in place of the character module.
* M. Hoshino, *On dominant dimension of Noetherian rings*, Osaka J. Math. 26 (1989),
  275–280, Theorem (the case `n = 1`).
* B. J. Müller, *The classification of algebras by dominant dimension*, Canad. J. Math. 20
  (1968), 398–409, §3, p. 400 (the faithful projective-injective module characterization) and
  Lemma 3 and Theorem 4, pp. 401–402 (dominant dimension of endomorphism rings via `Ext`, and
  left–right symmetry).
* H. Tachikawa, *Quasi-Frobenius Rings and Generalizations*, Lecture Notes in Mathematics 351,
  Springer (1973).
-/

public section

open CategoryTheory MulOpposite
open scoped ModuleCat.Algebra

namespace TauCeti

universe u v

variable (R : Type u) [CommRing R] [IsArtinianRing R]
  (A : Type v) [Ring A] [Algebra R A] [Module.Finite R A]

include R in
private theorem one_le_dominantDimension_op (h : 1 ≤ dominantDimension A) :
    1 ≤ dominantDimension Aᵐᵒᵖ := by
  rw [← Nat.cast_one, natCast_le_dominantDimension_iff, ObjectProperty.isSyzygy_one_iff] at h
  obtain ⟨P, f, hf, hfin, hp, hi⟩ := h
  have hf' : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 hf
  have hP : FaithfulSMul A P := FaithfulSMul.of_injective f.hom hf'
  obtain ⟨E, _, _, ι, hι, -⟩ := exists_isInjectiveEnvelope_quotient_jacobson.{u, u} R
  have := hι.moduleInjective
  have : Module.Projective A P := (IsProjective.iff_projective P).2 hp
  have : Module.Injective A P := Module.injective_module_of_injective_object A P
  have : Module.Finite R P := .trans A P
  have : Module.Finite R (MatlisDual R E P) := hι.finite_matlisDual P
  have : FaithfulSMul Aᵐᵒᵖ (MatlisDual R E P) := (MatlisDual.faithfulSMul_op_iff
    (MatlisDual.injective_evalₗ (N := P)
      (nontrivial_linearMap_of_isMaximal hι.length_quotient_linearMap_eq_one))).2 hP
  have : Module.Projective Aᵐᵒᵖ (MatlisDual R E P) :=
    hι.moduleProjective_op_matlisDual_of_injective
  have : Module.Injective Aᵐᵒᵖ (MatlisDual R E P) :=
    hι.moduleInjective_op_matlisDual_iff_projective.2 ‹_›
  exact one_le_dominantDimension_of_faithfulSMul R Aᵐᵒᵖ (MatlisDual R E P)

include R in
/-- An Artin algebra has positive right dominant dimension exactly when it has positive
left dominant dimension. -/
theorem one_le_dominantDimension_mulOpposite_iff :
    1 ≤ dominantDimension Aᵐᵒᵖ ↔ 1 ≤ dominantDimension A := by
  refine ⟨fun h ↦ ?_, one_le_dominantDimension_op R A⟩
  rw [(RingEquiv.opOp A).dominantDimension_eq]
  exact one_le_dominantDimension_op R Aᵐᵒᵖ h

include R in
/-- If an Artin algebra `Γ` has dominant dimension at least `n + 2`, so does `Γᵐᵒᵖ`. -/
private theorem natCast_add_two_le_dominantDimension_op (Γ : Type u) [Ring Γ] [Algebra R Γ]
    [Module.Finite R Γ] (n : ℕ) (h : ((n + 2 : ℕ) : ℕ∞) ≤ dominantDimension Γ) :
    ((n + 2 : ℕ) : ℕ∞) ≤ dominantDimension Γᵐᵒᵖ := by
  obtain ⟨B, _, _, _, M, hM, ⟨e⟩⟩ := exists_algEquiv_end_of_two_le_dominantDimension R Γ
    (le_trans (by exact_mod_cast (by omega : 2 ≤ n + 2)) h)
  rw [e.toRingEquiv.dominantDimension_eq, natCast_add_two_le_dominantDimension_end_iff R M hM]
    at h
  obtain ⟨E, _, _, ι, hι, -⟩ := exists_isInjectiveEnvelope_quotient_jacobson.{u, u} R
  have := hι.moduleInjective
  have hE := hι.length_quotient_linearMap_eq_one
  let N := hι.fgModuleCatMatlisDuality.functor.obj (Opposite.op M)
  have hN : IsGeneratorCogenerator N :=
    ((isGeneratorCogenerator_op_iff M).2 hM).of_equivalence _
  have hMR : IsFiniteLength R M.obj := isFiniteLength_of_finite_trans R B M.obj
  let eN : (Module.End B M.obj)ᵐᵒᵖ ≃+* Module.End Bᵐᵒᵖ N.obj :=
    (RingEquiv.op (ModuleCat.endRingEquiv M.obj).symm).trans
      ((ModuleCat.matlisDualEndRingEquiv hE hMR).trans (ModuleCat.endRingEquiv N.obj))
  rw [(RingEquiv.op e.toRingEquiv).dominantDimension_eq, eN.dominantDimension_eq,
    natCast_add_two_le_dominantDimension_end_iff R N hN]
  exact fun i hi ↦ (hι.subsingleton_ext_matlisDualObj_iff M M (i + 1)).2 (h i hi)

include R in
/-- The right dominant dimension of an Artin algebra is at least its left dominant dimension. -/
private theorem dominantDimension_le_dominantDimension_mulOpposite (Γ : Type u) [Ring Γ]
    [Algebra R Γ] [Module.Finite R Γ] :
    dominantDimension Γ ≤ dominantDimension Γᵐᵒᵖ := by
  refine ENat.forall_natCast_le_iff_le.1 fun m hm ↦ ?_
  match m, hm with
  | 0, _ => exact bot_le
  | 1, hm => exact (one_le_dominantDimension_mulOpposite_iff R Γ).2 (by exact_mod_cast hm)
  | n + 2, hm => exact natCast_add_two_le_dominantDimension_op R Γ n hm

/-- **Tachikawa**: an Artin algebra has the same left and right dominant dimension; the right
dominant dimension of `Γ` is `dominantDimension Γᵐᵒᵖ`. -/
theorem dominantDimension_mulOpposite (Γ : Type u) [Ring Γ] [Algebra R Γ] [Module.Finite R Γ] :
    dominantDimension Γᵐᵒᵖ = dominantDimension Γ := by
  refine le_antisymm ?_ (dominantDimension_le_dominantDimension_mulOpposite R Γ)
  rw [(RingEquiv.opOp Γ).dominantDimension_eq]
  exact dominantDimension_le_dominantDimension_mulOpposite R Γᵐᵒᵖ

end TauCeti
